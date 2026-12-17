import SectionThreePower
import ScanCoeff

/-! Applying both dense maps of the short-list formula one digit at a
time, keeping only coefficients through the requested degree. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial SharedScan
variable {K : Type} [Field K] {b k m n d R H : ℕ}

/-- Only the row digits in S and the column digits in its complement
index the layer. -/
abbrev Cell (m n : ℕ) (S : Finset (Fin d)) := (S → Fin n) × (↑Sᶜ → Fin m)

def address (S : Finset (Fin d)) (r : Word d n) (c : Word d m) : Cell m n S :=
  (fun i => r i.val,fun i => c i.val)

theorem address_congr (A : Fin n → Fin m → K[X]) (x : Word d m → K[X])
    (S : Finset (Fin d)) (r r' : Word d n) (c c' : Word d m)
    (eq : address S r c = address S r' c') :
    partialRow (fun _ => A) r x S c = partialRow (fun _ => A) r' x S c' := by
  have hr (i : Fin d) (hi : i ∈ S) : r i = r' i :=
    congrFun (congrArg Prod.fst eq) ⟨i,hi⟩
  have hc (i : Fin d) (hi : i ∉ S) : c i = c' i :=
    congrFun (congrArg Prod.snd eq) ⟨i,Finset.mem_compl.mpr hi⟩
  refine Finset.sum_congr rfl fun z _ => ?_
  have cond : (∀ i, i ∉ S → z i = c i) ↔ (∀ i, i ∉ S → z i = c' i) :=
    ⟨fun h i hi => (h i hi).trans (hc i hi),fun h i hi => (h i hi).trans (hc i hi).symm⟩
  rw [if_congr cond (congrArg (· * x z) (Finset.prod_congr rfl (fun i hi => by rw [hr i hi]))) rfl]

theorem cells (S : Finset (Fin d)) (hm : m ≤ R) (hn : n ≤ R) :
    Fintype.card (Cell m n S) ≤ R^d := by
  simp only [Cell,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left hn _) (Nat.pow_le_pow_left hm _)).trans_eq ?_
  rw [← pow_add,Nat.add_comm,Finset.card_compl_add_card,Fintype.card_fin]

/-- The formula is valid for arbitrary polynomial inputs, including
the vector of expanded terms supplied to the output map. -/
theorem vector_step (A : Fin n → Fin m → K[X]) (deg : ∀ i j, (A i j).natDegree ≤ H)
    (x : Word d m → K[X]) (r : Word d n) (S : Finset (Fin d))
    (c : Word d m) {i : Fin d} (hi : i ∉ S) (k : ℕ) :
    (partialRow (fun _ => A) r x (insert i S) c).coeff k =
      ∑ j, ∑ l ∈ Finset.range (H+1), if l ≤ k then (A (r i) j).coeff l *
        (partialRow (fun _ => A) r x S (Function.update c i j)).coeff (k-l) else 0 := by
  rw [partial_step _ _ _ _ _ hi]
  exact layer_coeff _ _ (deg _) k

/-- Weighted sums at the output are collected by degree before using Z.
Their positions depend on i+j, independently of the output word. -/
noncomputable def accumulated {F : Type} (t : ℕ) (s : Finset F)
    (left path : F → K[X]) (v : K[X]) : K[X] :=
  ∑ e ∈ s, ∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (t-i+1),
    X^(i+j) * C ((left e).coeff i * (path e * v).coeff j)

theorem accumulated_coeff {F : Type} (t : ℕ) (s : Finset F)
    (left path : F → K[X]) (v z : K[X]) :
    (z * accumulated t s left path v).coeff t =
      ∑ e ∈ s, ∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (t-i+1),
        (left e).coeff i * (path e * v).coeff j * z.coeff (t-i-j) := by
  simp only [accumulated,Finset.mul_sum,finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i hi =>
    Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  rw [mul_comm z, mul_assoc, coeff_X_pow_mul',ite_eq_left (by omega),coeff_C_mul,
    Nat.sub_sub]

/-- The multiplier may have large degree. Only the coefficients through
the requested index enter this convolution. -/
theorem moved_coeff (p v : K[X]) (j : ℕ) :
    (p*v).coeff j = ∑ i ∈ Finset.range (j+1), p.coeff i * v.coeff (j-i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem Powered.output {F : Type} (p : Powered K b k R H)
    (support : Word d R → Finset F) (left : F → K[X]) (path : Word d R → F → K[X])
    (x : Word d (b^2) → K) (y : Word d (b*k) → K) (i : Word d b) (l : Word d k)
    (expand : ∀ w : Word d R, evaluate (fun _ => p.P) w (fun u => C (x u)) =
      ∑ e ∈ support w, path w e * left e) :
    (∑ j : Word d b, x (pairWords (squareIndex b) (i,j)) *
      y (pairWords (columnIndex b k) (j,l))) =
    (evaluate (fun _ : Fin d => p.Z) (pairWords (columnIndex b k) (i,l))
      (fun w => accumulated (p.h*d) (support w) left (path w)
        (evaluate (fun _ => p.Y) w (fun v => C (y v))))).coeff (p.h*d) := by
  rw [p.extract support left path x y i l expand]
  unfold evaluate
  rw [finsetSum_coeff]
  exact Finset.sum_congr rfl fun _ _ => (accumulated_coeff ..).symm

end ThinMatmul.SectionThree
