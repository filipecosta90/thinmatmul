import ColumnXCode

/-! Normalization and zeroing unused ports in a single sparse step. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open WindowPower (budget)
open PackedFourier.X (join join_onto)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

open IntegralLayers (Coeff)
open BodyColumns (hit)
open BodyColumns.Action (Entry)
open Panel (total total_congr)

def finish (c : Entry hm k) (keep : Fin N → Bool) :
    IntegralLayers.Factor (extension hm).h (m:E m) (Fin N) (width n) where
  exponent := k
  rows i := Layer.Row.single i (if keep i then c else Graded.zeroCoeff hm k)

def normal (n D : ℕ) (c : Entry hm k) (keep : Fin N → Bool) : Program hm n D N where
  fs := [finish c keep]
  bs := [⟨0,1,1,by decide,fun _ => 0,fun _ => true⟩]
  stop := by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact le_rfl
  grade := by intro b hb; obtain rfl := List.mem_singleton.mp hb; exact .zero _ (by simp)
  law := by
    constructor
    · intro b hb j g hg _ i
      obtain rfl := List.mem_singleton.mp hb
      obtain rfl := List.mem_singleton.mp (List.mem_of_getElem? hg)
      exact ⟨rfl,fun _ h => (List.not_mem_nil h).elim⟩
    · intro j hj
      change j < 1 at hj
      exact ⟨_,List.mem_singleton_self _,⟨Nat.zero_le _,hj⟩,rfl⟩

theorem normal_run (n D : ℕ) (c : Entry hm k) (keep : Fin N → Bool) (v : Fin N → K hm)
    (i : Fin N) :
    Layer.run (raw (normal n D c keep).fs) v i =
      if keep i then c.raw * v i else 0 := by
  change (Layer.Row.single (P:=width n) i (if keep i then c else Graded.zeroCoeff hm k).raw).eval v = _
  rw [Layer.Row.eval_single]
  split
  · rfl
  · exact Lean.Grind.Semiring.zero_mul _

theorem normal_small (n D : ℕ) (c : Entry hm k) (keep : Fin N → Bool)
    (ok : ∃ z : ℕ, z ≤ m^k ∧ c.cleared = (z:E m))
    (small : m ≤ 2^SmoothOrders.commonBits n) (fit : SmoothOrders.commonBits n*k ≤ n^29) :
    (normal n D c keep).Small (n^29) := by
  intro f hf i u hu
  obtain rfl := List.mem_singleton.mp hf
  obtain rfl := List.mem_singleton.mp hu
  change Height _ (if keep i then c else Graded.zeroCoeff hm k).cleared _
  split
  · obtain ⟨z,hz,eq⟩ := ok
    rw [eq]
    have one : Height (SmoothOrders.orders m) (1:E m) 1 := (IntegralAlgebra.one _).height
    have hz' := one.natural z
    change Height _ ((z:E m)*(1:E m)) (1*z) at hz'
    rw [Lean.Grind.Semiring.mul_one,one_mul] at hz'
    refine hz'.weaken (hz.trans ((Nat.pow_le_pow_left small k).trans ?_))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) fit
  · exact Height.zero _ _

theorem tensor_sum (l : List (Axis hm)) (xs : List T) (v : T → K hm)
    (addr : T → coords l) (z : coords l) :
    tensor l (fun i => total xs (fun t => v t * hit (addr t) i)) z =
      total xs (fun t => v t * tensor l (hit (addr t)) z) := by
  have h := PackedFourier.X.tensor_linear l
  induction xs with
  | nil => exact congrFun h.zero z
  | cons t xs ih =>
    let row := fun i => total xs (fun k => v k * hit (addr k) i)
    change tensor l (plus (scale (v t) (hit (addr t))) row) z =
      v t * tensor l (hit (addr t)) z + total xs _
    rw [h.add,h.mul]
    exact congrArg (v t * tensor l (hit (addr t)) z + ·) ih

variable {U : Type} {ok : U → Prop} {f : ℕ} {a : U → S} {M : U → S → K hm}

theorem Code.sum (c : Code hm n k f ok a M) (xs : List U) (valid : ∀ u ∈ xs, ok u)
    (v : U → K hm) (j : S) :
    c.scalar.raw * tensor c.fs
      (fun i => total xs (fun t => v t * hit (c.source (a t)) i)) (c.target j) =
      total xs (fun t => M t j * v t) := by
  rw [tensor_sum,Panel.through_total _ _ (c.scalar.raw * ·)
    (Lean.Grind.Semiring.left_distrib _)]
  apply total_congr
  intro u hu
  rw [← c.exact_at u (valid u hu)]
  grind

end
end ThinMatmul.IntegralAlgebra.ColumnX
