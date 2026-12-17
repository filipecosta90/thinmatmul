import RamWireFreeze

/-! Meter the actual three register lists before decoding the
physical address tapes. The parameter q charges raw access, copying
and equality, including the two port lookups and first-key choice
operations. The bit-list encoding of the bounded fields is charged
by Archive.physicalSetup. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight Transpose
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
variable {I x y k r e u v a b c d n q : ℕ} {A B : Type}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

def build (P : Network Int A B) (t : Test P.Reg) (q : ℕ) : Listing A B × ℕ :=
  let l := run P t
  let b := l.2
  let n := P.inputs.size + P.gates.length + P.outputs.size
  (l.1,b.work + 8*b.digits + 8*(q+1)*(b.calls + 8*n + 1))

theorem build_ok (P : Network Int A B) (t : Test P.Reg) (q : ℕ) :
    (build P t q).1 = freeze P ∧ (build P t q).2 = price P t q := by
  refine ⟨run_eq ..,?_⟩
  rw [price,frozen_size]
  rfl

def stage (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (q : ℕ) : Frame I x y k r e u v × ℕ :=
  let x := build D.first (ordinary D.first q) q
  let y := build D.right (ordinary D.right q) q
  let z := build D.decode (ordinary D.decode q) q
  (⟨List.ofFn F.choose,List.length_ofFn,x.1,y.1,z.1⟩,
    x.2+y.2+z.2+16*(q+1)*(r+1))

theorem stage_ok (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (q : ℕ) : (stage F D q).1 = frame F D := by
  simp only [stage,frame,(build_ok ..).1]

theorem stage_bound (F : ListForm Int (Target I x y k) r e) (D : Batch F u v)
    (q : ℕ) (le : (frame F D).size ≤ n) :
    (stage F D q).2 ≤ 4096*(q+1)*(n+1)^2 := by
  unfold Frame.size frame at le
  dsimp only at le
  simp only [stage,(build_ok ..).2]
  have hx := ordinary_bound D.first q (n:=n) (by omega)
  have hy := ordinary_bound D.right q (n:=n) (by omega)
  have hz := ordinary_bound D.decode q (n:=n) (by omega)
  have a := Nat.mul_le_mul_left (16*(q+1))
    ((Nat.succ_le_succ (show r ≤ n by omega)).trans (Nat.le_self_pow (by decide : 2≠0) _))
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hx hy) hz) a).trans
  simp only [Nat.succ_eq_add_one,mul_assoc 256,mul_assoc 16,mul_assoc 4096]
  omega

def read (q : ℕ) : {a b c d : ℕ} → Script a b c d → Archive a b c d × ℕ
  | _,_,_,_, .vector a b => (.start a b,0)
  | _,_,_,_, .stage prev F D _ _ _ _ hi hx hk hu hv rows inner _ _ _ =>
    let p := read q prev
    let f := stage F D q
    (.step p.1 f.1 hi hx hk hu hv rows inner,p.2+f.2)

def fee (s : Script a b c d) (q : ℕ) := (read q s).2

theorem read_eq (s : Script a b c d) (q : ℕ) : (read q s).1 = extract s := by
  induction s with
  | vector => rfl
  | stage prev F D ok first right out hi hx hk hu hv rows inner ha hb hc ih =>
    simp only [read,ih,stage_ok,extract]

theorem fee_le (s : Script a b c d) (q : ℕ) (n : ℕ) (le : (extract s).size ≤ n) :
    fee s q ≤ d*(4096*(q+1)*(n+1)^2) := by
  induction s with
  | vector => exact Nat.zero_le _
  | stage prev F D ok first right out hi hx hk hu hv rows inner ha hb hc ih =>
    rw [extract,Archive.size] at le
    rw [fee,read,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) (stage_bound F D q (by omega))

theorem fee_bound (s : Script a b c d) (q : ℕ) :
    fee s q ≤ d*(4096*(q+1)*((extract s).size+1)^2) :=
  fee_le s q _ le_rfl

theorem extraction (s : Script a b c d) (q : ℕ) :
    let data := (read q s).1
    Tape.read (replay data).tape = some (machine s.emit.P) ∧
    fee s q + data.physicalSetup ≤
      d*(4096*(q+1)*(data.size+1)^2)+d*(2^46*(data.size+1)^3) := by
  rw [read_eq]
  exact ⟨archived s,Nat.add_le_add (fee_bound s q) (Archive.physical_bound s).1⟩

end ThinMatmul.WordRAM.Flat.Freeze
