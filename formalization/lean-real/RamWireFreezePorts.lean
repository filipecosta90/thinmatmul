import RamWireFreezeScript

/-! Raw labels used by the two marginal banks. A finite word is
supplied as a tuple of materialized coordinates. Each peeling or
pairing step accounts for the tag and projection operations.
The cost of evaluating an arbitrary function to obtain the original
coordinates is separate from this representation cost. -/
namespace ThinMatmul.WordRAM.Flat.Physical.Port
variable {A B : Type}

def empty : Port Unit where
  width := 0
  price := 2
  put _ := []
  get l := some ((),l)
  write _ := 2
  read _ := 2
  write_le _ := le_rfl
  read_le _ _ := le_rfl
  fit _ := le_rfl
  cancel _ _ := rfl

private def code (u : Port A) (f : B → A) (g : A → B)
    (e : ∀ b, g (f b) = b) : Port B where
  width := u.width
  price := u.price+4
  put b := u.put (f b)
  get l := (u.get l).map fun i => (g i.1,i.2)
  write b := u.write (f b)+4
  read l := u.read l+4
  write_le _ := Nat.add_le_add_right (u.write_le _) _
  read_le _ _ := Nat.add_le_add_right (u.read_le _ _) _
  fit _ := u.fit _
  cancel _ _ := by simp only [u.cancel,Option.map_some,e]

def option (u : Port A) : Port (Option A) :=
  (empty.plus u).code (fun | none => .inl () | some a => .inr a)
    (fun | .inl _ => none | .inr a => some a) (by intro a;cases a <;> rfl)

theorem option_width (u : Port A) : u.option.width = u.width+1 := by
  simp only [option,code,empty,plus,zero_add]

theorem option_price (u : Port A) : u.option.price = u.price+10 := by
  simp only [option,code,empty,plus]
  omega

def axis (u : Port A) : (d : ℕ) → Port (Fin d → A)
  | 0 => empty.code (fun _ => ()) (fun _ => Fin.elim0)
      (by intro f;funext i;exact Fin.elim0 i)
  | d+1 => (u.pair (axis u d)).code (fun f => (f 0, fun i => f i.succ))
      (fun p => Fin.cases p.1 p.2)
      (by intro f;funext i;cases i using Fin.cases <;> rfl)

theorem axis_width (u : Port A) (d : ℕ) : (u.axis d).width = d*u.width := by
  induction d with
  | zero => simp only [axis,code,empty,zero_mul]
  | succ d ih =>
    simp only [axis,code,pair,ih,Nat.succ_mul,add_comm]

theorem axis_price (u : Port A) (d : ℕ) :
    (u.axis d).price = 6+d*(u.price+4*(u.width+1)+4) := by
  induction d with
  | zero => simp only [axis,code,empty,zero_mul,add_zero]
  | succ d ih =>
    simp only [axis,code,pair,ih,Nat.succ_mul]
    omega

def record (u : Port A) (n : ℕ) : Port (Straight.Record.Reg A n) :=
  (u.plus (fin n)).option

theorem record_width (u : Port A) (n : ℕ) :
    (u.record n).width = u.width+n+3 := by
  simp only [record,option_width,plus,fin]
  omega

theorem record_price (u : Port A) (n : ℕ) :
    (u.record n).price = u.price+16*(n+1)+14 := by
  simp only [record,option_price,plus,fin]

end ThinMatmul.WordRAM.Flat.Physical.Port


namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight Panel
variable {I O D : Type} {d n : ℕ}

/-- Use a bit-coded comparison instead of a comparison oracle. -/
def numbered (P : Transpose.Network Int I O) (u : Physical.Port P.Reg) :=
  build P (Test.encoded u) (Test.allowance u)

theorem numbered_eq (P : Transpose.Network Int I O) (u : Physical.Port P.Reg) :
    (numbered P u).1 = freeze P := (build_ok ..).1

theorem numbered_bound (P : Transpose.Network Int I O) (u : Physical.Port P.Reg)
    (le : (freeze P).size ≤ n) :
    (numbered P u).2 ≤ 256*(Test.allowance u+1)*(n+1)^2 :=
  (build_ok ..).2.trans_le (bit_bound P u le)

theorem compiled [DecidableEq O] (P : Transpose.Network Int I O) (u : Physical.Port P.Reg)
    (f : Physical.Port I) (g : Physical.Port O) :
    Physical.materialize f g (numbered P u).1 = Straight.Emit.lower P :=
  emitted P (Test.encoded u) f g

def lowered (P : Transpose.Network Int I O) (u : Physical.Port P.Reg) :=
  numbered (IntegerGates.lower P) (u.plus Physical.Port.empty)

theorem lowered_bound (P : Transpose.Network Int I O) (u : Physical.Port P.Reg)
    (le : (freeze (IntegerGates.lower P)).size ≤ n) :
    (lowered P u).1 = freeze (IntegerGates.lower P) ∧
    (lowered P u).2 ≤ 256*(Test.allowance u+33)*(n+1)^2 := by
  unfold lowered
  refine ⟨numbered_eq (IntegerGates.lower P) (u.plus Physical.Port.empty),
    (numbered_bound (IntegerGates.lower P) (u.plus Physical.Port.empty) le).trans_eq ?_⟩
  have h : Test.allowance (u.plus Physical.Port.empty)+1 = Test.allowance u+33 := by
    simp only [Test.allowance,Physical.Port.empty,Physical.Port.plus];omega
  exact congrArg (fun a => 256*a*(n+1)^2) h

end ThinMatmul.WordRAM.Flat.Freeze
