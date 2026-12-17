import BorderWave
import BorderTerminal

/-! Harvest whole blocks across every surviving key. The row and
column floor errors are paid only once. The integer width inequality
is tested before any blocks are pooled. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {I : Type}
variable {r a b c d e f q : ℕ} {ε σ : ℝ}

theorem Deg.filterList (l : List I) (p : I → Bool) (A : I → Tensor K) :
    Deg (collect (l.map A)) (collect ((l.filter p).map A)) := by
  induction l with
  | nil => exact Deg.refl _
  | cons i l ih =>
    rw [List.map_cons,collect,List.filter_cons]
    split
    · rw [List.map_cons,collect]
      exact (Deg.refl _).sum ih
    exact (Deg.dropL ..).trans ih

theorem AtOne.prod {A R : Tensor K} (h : AtOne A) (g : AtOne R) : AtOne (A.prod R) := by
  obtain ⟨x,y,z,e⟩ := h
  obtain ⟨u,v,w,t⟩ := g
  exact ⟨(x,u),(y,v),(z,w),by simp [Tensor.prod,e,t]⟩

namespace Stack
variable (U : Stack I) (take : I → Bool)

def tiles (a b : ℕ) (i : I) := (U.dots i 1 / a)*(U.dots i 2 / b)
def blocks (a b : ℕ) :=
  ((U.keys.filter take).map fun i => U.tiles a b i * U.count i).sum

theorem harvest (P : I → Tensor K)
    (one : ∀ i ∈ U.keys.filter take, AtOne (P i))
    (width : ∀ i ∈ U.keys.filter take, U.tiles a b i*c ≤ U.dots i 0) :
    Deg (U.full P) ((multiplication K a b c).prod (diag K (U.blocks take a b))) := by
  refine (Deg.filterList _ take (U.item P)).trans ?_
  refine Deg.pool _ _ (fun i => U.tiles a b i * U.count i) ?_
  intro i hi
  have parts := tile K (Nat.div_mul_le_self (U.dots i 1) a)
    (Nat.div_mul_le_self (U.dots i 2) b) (width i hi)
  exact (take_matrix _ _ (one _ hi)).trans ((parts.keep _).trans (Deg.copies ..))

theorem cleaned (P : I → Tensor K) (base : Ranked r (U.full P))
    (one : ∀ i ∈ U.keys.filter take, AtOne (P i))
    (width : ∀ i ∈ U.keys.filter take, U.tiles a b i*c ≤ U.dots i 0)
    (next : Ranked q (multiplication K d e f)) (room : q ≤ U.blocks take a b) :
    Ranked r (multiplication K (a*d) (b*e) (c*f)) :=
  base.transfer ((U.harvest take P one width).trans (outer next room))

theorem full_tiles (ha : 0 < a) (hb : 0 < b) (small : ε ≤ 1) (i : I)
    (x : (a:ℝ) ≤ ε*U.dots i 1) (y : (b:ℝ) ≤ ε*U.dots i 2) :
    (1-ε)^2*U.dots i 1*U.dots i 2 ≤ (a:ℝ)*b*U.tiles a b i := by
  have nn := sub_nonneg.mpr small
  have k := mul_le_mul (floor_loss ha x) (floor_loss hb y)
    (by positivity) (by positivity)
  unfold tiles
  push_cast
  exact le_trans (le_of_eq (by ring)) (k.trans_eq (by ring))

theorem quota (ha : 0 < a) (hb : 0 < b) (small : ε ≤ 1) (pos : 0 ≤ σ)
    (p : I → ℝ)
    (x : ∀ i ∈ U.keys.filter take, (a:ℝ) ≤ ε*U.dots i 1)
    (y : ∀ i ∈ U.keys.filter take, (b:ℝ) ≤ ε*U.dots i 2)
    (cap : ∀ i ∈ U.keys.filter take, p i ≤ σ*U.dots i 1*U.dots i 2) :
    (1-ε)^2 * totalWeight (U.keys.filter take) (U.price p) ≤
      σ*(a:ℝ)*b*U.blocks take a b := by
  unfold blocks
  rw [← totalWeight.naturals,← totalWeight.factor,← totalWeight.factor]
  refine totalWeight.mono _ ?_
  intro i hi
  have all := mul_le_mul_of_nonneg_left (U.full_tiles ha hb small i (x i hi) (y i hi))
    (show 0 ≤ σ*U.count i by positivity)
  have bound := mul_le_mul_of_nonneg_left (cap i hi)
    (show 0 ≤ (1-ε)^2*U.count i by positivity)
  unfold price
  push_cast
  rw [← mul_assoc]
  exact bound.trans (le_trans (le_of_eq (by ring)) (all.trans_eq (by ring)))

end Stack
end ThinMatmul.Border
