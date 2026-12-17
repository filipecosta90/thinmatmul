import FieldSizes
/-! The one-lane field evaluator, including construction of the
multiplication table from the defining polynomial. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

open PackedRam (matrix)
variable {Q : MM a b c}

def factor (C k : ℕ) :=
  wideRate C (k+3) (rootPrice k) + 128*(C*C+C*C*C)

def Executed (C h d e f k : ℕ) (Q : MM a b c) (fee W : ℕ) (z : ℝ)
    (hp : 2 ≤ p) (r : ℕ) :=
  let layout := Monic.digits hp r
  ∀ eq : DecidableEq Q.W,
    let v : Named a b c := ⟨Q,eq⟩
    Tape.read v.tape = some (machine Q) ∧ v.tape.length < W ∧
    (∀ j ∈ v.tape, j < W) ∧ ∃ chip : Chip (2*C), chip.Small h ∧
      let L := v.charge fee fee + v.emit.elapsed chip h 1 layout.length a b c (k+3) + Monic.prepare r
      L + d*f < W ∧ (L:ℝ) ≤ factor C k * z ∧
      ∀ (poly : List ℕ) (X : Grid d e → Monic.V p r) (Y : Grid e f → Monic.V p r),
        let product := matrix (bi (Monic.arithmetic hp r poly).op) X Y
        v.emit.amplify chip W h 1 layout.length (lengthBits 0 layout) a b c (k+3) d e f
          (Monic.table p r poly) (binary layout 1 X) (binary layout 1 Y) = binary layout 1 product ∧
        ∀ (K : Type) [Field K] (φ : ZMod p →+* K) (θ : K), Monic.Root φ θ poly r →
          ∀ o : Grid d f, Monic.value φ θ (product o) =
            ((List.finRange e).map fun j =>
              Monic.value φ θ (X (o.1,j)) * Monic.value φ θ (Y (j,o.2))).sum

theorem prepare (hh : 0<h) (budget : 2^(16*h) ≤ d*f)
    (fit : r*PackedRam.width p ≤ C*h) (df : ((d*f:ℕ):ℝ) ≤ z) :
    (Monic.prepare r:ℝ) ≤ ((128*(C*C+C*C*C):ℕ):ℝ)*z := by
  have g := PackedRam.lanes_pos h (r*PackedRam.width p)
  have le := blocks_min (n:=f) g (Nat.le_mul_of_pos_right f g)
  have h₀ := (Monic.prepare_bound hh budget fit).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d le))
  apply le_trans (Nat.cast_le.mpr h₀)
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left df (by positivity)

theorem execute {W F : ℕ} (hp : 2 ≤ p)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (ok : Q.Correct)
    (hh : 0<h) (budget : 2^(16*h) ≤ d*f) (fit : r*PackedRam.width p ≤ C*h)
    (df : ((d*f:ℕ):ℝ) ≤ z) (qw : (Q.work:ℝ) ≤ z)
    (clock : BoundaryMeter C h d e f k (Monic.digits hp r) Q F
      (wideRate C (k+3) (rootPrice k) * z))
    (room : capacity h C ≤ W) (limit : ((factor C k:ℝ)+1024)*z < W) :
    Executed C h d e f k Q F W z hp r := by
  intro eq
  let v : Named a b c := ⟨Q,eq⟩
  obtain ⟨read,_,_,_,run⟩ := clock eq
  obtain ⟨chip,small,cost,out⟩ := run _ room
  have pos : 0 < Q.work := (Nat.mul_pos ha hc).trans_le
    ((le_max_right _ _).trans ((all_areas ok ha hb hc).trans (by unfold Bilinear.work;omega)))
  obtain ⟨len,legal⟩ := tape v ha hb hc ok le_rfl pos
  have tapeLimit : 11*Q.work < W := by
    have z₀ := (Nat.cast_nonneg _).trans qw
    have f₀ : 0 ≤ (factor C k:ℝ)*z := by positivity
    have : (11:ℝ)*Q.work < W := by linarith
    exact_mod_cast this
  let L := v.charge F F + v.emit.elapsed chip h 1 (Monic.digits hp r).length a b c (k+3)
  have clock₀ : ((L + Monic.prepare r:ℕ):ℝ) ≤ factor C k * z := by
    rw [factor,Nat.cast_add L,Nat.cast_add (wideRate _ _ _),add_mul]
    exact add_le_add cost (prepare hh budget fit df)
  refine ⟨read,len.trans_lt tapeLimit,fun j hj =>
    (legal j hj).trans_lt (by change 3*Q.work < W; omega),chip,small,?_,clock₀,?_⟩
  · have z₀ := (Nat.cast_nonneg _).trans qw
    apply Nat.cast_lt (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    exact lt_of_le_of_lt (add_le_add clock₀ df) (by linarith)
  · intro poly X Y
    exact ⟨out (Monic.arithmetic hp r poly) X Y,
      fun _ _ φ θ root => Monic.field_result hp φ θ poly root X Y⟩

end ThinMatmul.Aspect.Mesh.Field
