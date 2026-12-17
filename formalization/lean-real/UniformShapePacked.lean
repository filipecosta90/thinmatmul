import UniformShapeTime
/-! Execute the amplified circuit with a single lane for any supplied
biadditive operation. The tape charge includes generation on each query. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
open PackedRam (matrix)
variable {a b c d e f k h C W fee : ℕ} {U : Type} [AddCommGroup U] {l : List (Digit U)}
variable {P : ParserCharge} {T : Tariff}
variable {A B x u z : ℝ} {Q : MM a b c}

def rate (C k : ℕ) := wideRate C (k+3) (rootPrice k)

def Ran (C h d e f k : ℕ) (l : List (Digit U)) (Q : MM a b c) (fee W : ℕ) (z : ℝ) :=
  ∀ eq : DecidableEq Q.W,
    let v : Named a b c := ⟨Q,eq⟩
    Tape.read v.tape = some (machine Q) ∧ v.tape.length < W ∧
    (∀ j ∈ v.tape, j < W) ∧ ∃ chip : Chip (2*C), chip.Small h ∧
      let L := v.charge fee fee + v.emit.elapsed chip h 1 l.length a b c (k+3)
      L + 1024*(d*f) < W ∧ (L:ℝ) ≤ rate C k * z ∧
      ∀ (D : Instance l) (X : Grid d e → U) (Y : Grid e f → U),
        v.emit.amplify chip W h 1 l.length (lengthBits 0 l) a b c (k+3) d e f
          D.input (binary l 1 X) (binary l 1 Y) = binary l 1 (matrix (bi D.op) X Y)

theorem addresses {L R : ℕ} (clock : (L:ℝ) ≤ R*z) (area : ((d*f:ℕ):ℝ) ≤ z)
    (cap : ((R:ℝ)+1024)*z < W) : L + 1024*(d*f) < W := by
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_mul (1024:ℕ)]
  rw [add_mul] at cap
  exact lt_of_le_of_lt (add_le_add clock (by norm_num;simpa only [Nat.cast_mul] using area)) cap

theorem run (ha : 0<a) (hb : 0<b) (hc : 0<c) (ok : Q.Correct)
    (df : ((d*f:ℕ):ℝ) ≤ z) (qw : (Q.work:ℝ) ≤ z)
    (clock : BoundaryMeter C h d e f k l Q fee (rate C k * z))
    (room : capacity h C ≤ W) (limit : ((rate C k : ℝ)+1024)*z < W) :
    Ran C h d e f k l Q fee W z := by
  intro eq
  let v : Named a b c := ⟨Q,eq⟩
  obtain ⟨read,_,_,_,go⟩ := clock eq
  obtain ⟨chip,small,cost,out⟩ := go _ room
  have pos : 0 < Q.work := (Nat.mul_pos ha hc).trans_le
    ((le_max_right _ _).trans ((all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)))
  obtain ⟨len,legal⟩ := Field.tape v ha hb hc ok le_rfl pos
  have low : 0 ≤ z := (Nat.cast_nonneg _).trans qw
  have lim : 11*Q.work < W := by
    have pr : 0 ≤ (rate C k:ℝ)*z := by positivity
    have : (11:ℝ)*Q.work < W := by linarith
    exact_mod_cast this
  exact ⟨read,len.trans_lt lim,fun j hj => (legal j hj).trans_lt
    (by change 3*Q.work < W;omega),chip,small,addresses cost df limit,cost,out⟩

def Packed (P : ParserCharge) (T : Tariff) (C h W : ℕ) (A B x u : ℝ) (e : ℕ)
    (l : List (Digit U)) : Prop :=
  let k := power P T
  let t := k+3
  let a := side (A*(x/t))
  let b := side ((logb 2 e / x)*(x/t))
  let c := side (B*(x/t))
  Ran C h (side (A*x)) e (side (B*x)) k l (Mesh.build a b c).P
    (Mesh.charge P T a b c) W ((2:ℝ)^(u*x))

theorem packed (bill : Paid P T A (logb 2 e/x) B x u)
    (hx : 0<x) (he : 0<e) (hh : 0<h) (budget : 2^(16*h) ≤ side (A*x)*side (B*x))
    (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h) (ok : Valid l)
    (room : capacity h C ≤ W) (limit : ((rate C (power P T) : ℝ)+1024)*2^(u*x) < W) :
    Packed P T C h W A B x u e l := by
  have ht : 0 < power P T+3 := by omega
  have clock := bill.2.2 hh budget hs fit ok
  rw [middle he hx] at clock
  obtain ⟨df,qw⟩ := Field.volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
    (scale_le ht A _) (scale_le ht B _) bill.2.1
  exact run (side_pos _) (side_pos _) (side_pos _) bill.1 df qw clock room limit

end ThinMatmul.Aspect.Mesh.Transition
