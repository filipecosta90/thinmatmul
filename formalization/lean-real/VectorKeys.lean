import VectorPrefix
import VectorRadix
import FiniteCompile
import RawBank
import TraceBudget

/-! Port queries on arbitrary input words and on product ordinals.
The same algorithm covers missing keys and unused slot positions. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 300000
namespace ThinMatmul.RawPort
open WindowPower StoppedList PowerDigits RawPort.Vector
open Cascade.Compile (Poly)

def letterCost (M : ℕ) := (M+1)*16
def wordCost (M t : ℕ) := (t+1)*(digits M + letterCost M + 64)
def wiringFee (M : ℕ) := wordCost M M

theorem wiringFee_poly {f : ℕ → ℕ} (p : Poly f) :
    Poly (fun n => wiringFee (f n)) := by
  have h := Poly.constant
  have a := p.add (h 1)
  have b := ((p.add p).add (h 4)).power 2
  have d := ((h 3).mul ((((h 2).add (p.mul b)).add ((h 3).mul b)).add (h 16))).add (h 128)
  exact a.mul ((d.add (a.mul (h 16))).add (h 64))

variable {M t r I x y : ℕ} {J S : Type}

theorem word_bound (le : t ≤ M) : wordCost M t ≤ wiringFee M := by
  unfold wiringFee wordCost;gcongr

theorem word_succ (M t : ℕ) :
    wordCost M (t+1) = wordCost M t + (digits M + letterCost M + 64) := by
  unfold wordCost;rw [Nat.succ_mul (t+1)]

namespace Vector

def ordSlots (g : Fin r → S) (p : Read g (letterCost M))
    (a : AxisCode (wire r) t (digits M)) :
    ∀ i, i ≤ t → Read (slots g i) (wordCost M i)
  | 0, _ => ⟨fun _ => ((),1),fun _ => rfl,by intro;unfold wordCost;omega⟩
  | i+1, e =>
    let prev := ordSlots g p a i (Nat.le_of_succ_le e)
    let split := a.split i e
    { run w :=
        let b := split.run w
        let u := p.run b.1.1
        let v := prev.run b.1.2
        ((u.1,v.1),b.2+u.2+v.2+16)
      ok w := by simp only [p.ok,prev.ok,split.ok,slots];rfl
      fee w := by
        have h := split.fee w
        have s := p.fee (split.run w).1.1
        have f := prev.fee (split.run w).1.2
        dsimp only
        rw [word_succ]
        omega }

def wordKeys (g : J → Option (Input I x y)) (p : Read g (letterCost M))
    (a : AxisCode (block I x y) t (digits M)) :
    ∀ i, i ≤ t → Read (keys g i) (wordCost M i)
  | 0, _ =>
    { run w := match w with | [] => (some (block I x y).unit,8) | _ :: _ => (none,8)
      ok w := by cases w <;> rfl
      fee w := by cases w <;> dsimp only [wordCost] <;> omega }
  | i+1, e =>
    let prev := wordKeys g p a i (Nat.le_of_succ_le e)
    let join := a.join i e
    { run w := match w with
        | [] => (none,8)
        | c :: cs =>
          let u := p.run c
          let v := prev.run cs
          match u.1, v.1 with
          | some x, some y =>
            let w := join.run (x,y)
            (some w.1,u.2+v.2+w.2+16)
          | _, _ => (none,u.2+v.2+16)
      ok w := by
        cases w with
        | nil => rfl
        | cons c cs =>
          simp only [p.ok,prev.ok,join.ok,keys]
          cases g c <;> cases keys g i cs <;> rfl
      fee w := by
        rw [word_succ]
        cases w with
        | nil => dsimp only;omega
        | cons c cs =>
          have h := p.fee c
          have s := prev.fee cs
          dsimp only
          split
          · rename_i a b _ _
            have l := join.fee (a,b)
            omega
          · omega }

def atLetters (g : Unpadded.Layout J S) (p : Read g.atSlot (letterCost M)) :
    ∀ i, Read (StoppedList.source g i) (wordCost M i)
  | 0 => ⟨fun _ => (some [],4),fun _ => rfl,by intro;unfold wordCost;omega⟩
  | i+1 =>
    let prev := atLetters g p i
    { run z :=
        let u := p.run z.1
        let v := prev.run z.2
        (u.1.bind (fun j => v.1.map (List.cons j)),u.2+v.2+16)
      ok z := by simp only [p.ok,prev.ok,StoppedList.source]
      fee z := by
        have h := p.fee z.1
        have s := prev.fee z.2
        dsimp only
        rw [word_succ]
        omega }

end Vector
end ThinMatmul.RawPort
