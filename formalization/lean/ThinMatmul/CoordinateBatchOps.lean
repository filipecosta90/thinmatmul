import ThinMatmul.GroupedRectBankMany
import ThinMatmul.GroupedRectCombineMaps

/-!
# Integer arithmetic on a bank of algebra coordinates

An update first reads its entire old row from a shared register bank.
The new coordinates may be read arbitrarily often. Clearing a register
just switches to an existing zero port.
-/
namespace ThinMatmul.CoordinateBatch
open Lean.Grind Transpose ScanCircuit GroupedRect Copies
universe w
variable {A : Type w} [CommRing A] {I : Type} {a : Nat}
  (D : Coordinates Int A a)

theorem zero (i : Fin a) : D.coord i 0 = 0 := by
  have h := D.add i 0 0
  rw [Semiring.add_zero] at h
  omega

theorem sub (i : Fin a) (x y : A) : D.coord i (x-y) = D.coord i x - D.coord i y := by
  have h := D.add i (x-y) y
  rw [show x-y+y=x by grind] at h
  omega

theorem input_coord (i : Fin a) (x : Int) : D.coord i (D.embed x) = D.coord i 1*x := by
  rw [← D.linear,Semiring.one_mul]

theorem shift (c x : A) (i : Fin a) :
    D.coord i (c*x) = sumOn (List.finRange a) fun j => D.coord i (c*D.base j) * D.coord j x := by
  have e := congrArg (fun z => D.coord i (c*z)) (D.expand x)
  simp only [← sumOn_mul,← Semiring.mul_assoc,D.linear,D.sum] at e
  exact e.symm

theorem mix (B : Bank Int I) (X Y : (I → Int) → Fin a → Int) (c : Fin a → Int)
    (hx : ∀ i, B.Has (fun z => X z i)) (hy : ∀ i, B.Has (fun z => Y z i)) :
    B.Builds (8*a) (fun C => ∀ i, C.Has (fun z => X z i + c i * Y z i)) := by
  let V (z : I → Int) (i : Fin a) (_ : Unit) := X z i + c i * Y z i
  have one : ∀ i ∈ List.finRange a, ∀ C, B.Keeps C → C.Builds (2*4)
      (fun E => ∀ o, E.Has (fun z => V z i o)) := by
    intro i _ C bc
    let W (_ : Unit) (b : Bool) : Int := if b then c i else 1
    let P := Dense.network Schedule.bits Dense.one (by decide) (by decide) W
    let U (z : I → Int) (b : Bool) := if b then Y z i else X z i
    have ports : ∀ b, C.Has (fun z => U z b) := by
      intro b
      cases b
      · exact bc _ (hx i)
      · exact bc _ (hy i)
    obtain ⟨E,h,ce,out⟩ := C.call P U ports
    have price : P.cost = 8 := by rw [show P = _ from rfl,Dense.cost]; rfl
    refine ⟨E,by rw [price] at h; exact h,ce,?_⟩
    intro o
    have e : (fun z => P.eval (U z) o) = fun z => V z i o := by
      funext z
      unfold P
      rw (config := {transparency := .default}) [Dense.correct]
      simp [ScanCircuit.dot,Schedule.bits,W,U,V]
    exact e ▸ out o
  obtain ⟨C,h,bc,values⟩ := B.repeatCalls (List.finRange a) 4 V one
  rw [List.length_finRange,Nat.mul_comm a,← Nat.mul_assoc] at h
  exact ⟨C,h,bc,fun i => values i (List.mem_finRange _) ()⟩

theorem scale (B : Bank Int I) (x : (I → Int) → A) (c : A)
    (port : ∀ i, B.Has (fun z => D.coord i (x z))) :
    B.Builds (8*a^2) (fun C => ∀ i, C.Has (fun z => D.coord i (c*x z))) := by
  let P := Dense.network (Schedule.fin a) (Schedule.fin a)
    (List.nodup_finRange _) (List.nodup_finRange _) (fun i j => D.coord i (c*D.base j))
  let U := fun z i => D.coord i (x z)
  obtain ⟨C,h,bc,out⟩ := B.call P U port
  have size : P.cost ≤ 8*a^2 := by
    unfold P
    rw (config := {transparency := .default}) [Dense.cost,Schedule.size_fin,Nat.mul_assoc]
    have p := Nat.le_self_pow (by decide : 2 ≠ 0) a
    rw [← Nat.pow_two]
    omega
  refine ⟨C,Nat.le_trans h (Nat.add_le_add_left size _),bc,?_⟩
  intro i
  have e : (fun z => P.eval (U z) i) = fun z => D.coord i (c*x z) := by
    funext z
    unfold P
    rw (config := {transparency := .default}) [Dense.correct,shift]
    rfl
  exact e ▸ out i

end ThinMatmul.CoordinateBatch
