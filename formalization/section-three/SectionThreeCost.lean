import SectionThreeVector

/-! Direct counts for evaluating the right input, accumulating the
expanded products and applying the output tensor one digit at a time. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Polynomial SharedScan
variable {K : Type} [Field K] {b k m n d R H t : ℕ}

/-- Layer j ends with the digits 0 through j processed. -/
def throughDigit (j : Fin d) := Finset.univ.filter (fun i => i ≤ j)

/-- Each output coefficient costs at most two operations per input
digit and possible degree of the fixed matrix entry. -/
noncomputable def denseWork (d m n H t : ℕ) :=
  ∑ j : Fin d, Fintype.card (Cell m n (throughDigit j)) * ((t+1)*m*(H+1)*2)

theorem dense_work (hm : m ≤ R) (hn : n ≤ R) :
    denseWork d m n H t ≤ R^d * (d*(t+1)*R*(H+1)*2) := by
  have cap : (t+1)*m*(H+1)*2 ≤ (t+1)*R*(H+1)*2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm))
  calc
    _ ≤ ∑ _ : Fin d, R^d * ((t+1)*R*(H+1)*2) :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul (cells (throughDigit j) hm hn) cap)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,Finset.card_fin]; ring

def triples (t : ℕ) := ∑ i ∈ Finset.range (t+1), (t-i+1)

/-- For each term, charge a coefficient convolution of length j+1, a
product with the saved form and one addition into the coefficient slot. -/
def pathWork (t : ℕ) :=
  ∑ i ∈ Finset.range (t+1), ∑ j ∈ Finset.range (t-i+1), (2*(j+1)+2)

theorem triple_bound (t : ℕ) : triples t ≤ (t+1)^2 := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (t+1), (t+1) := Finset.sum_le_sum fun i _ => by omega
    _ = _ := by simp [sq]

theorem path_work (t : ℕ) : pathWork t ≤ triples t * (2*(t+1)+2) := by
  rw [triples, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (t-i+1), (2*(t+1)+2) :=
      Finset.sum_le_sum fun j hj => by simp only [Finset.mem_range] at hj; omega
    _ = _ := by simp

noncomputable def vectorWork (d n R H t count : ℕ) :=
  denseWork d n R H t + denseWork d R n H t + count * pathWork t

theorem vector_work (hn : n ≤ R) (ht : t ≤ H*d) (count : ℕ) :
    vectorWork d n R H t count ≤
      (R^d + count) * (4*(R+1)*(H+1)^3*(d+1)^3) := by
  let s := (H+1)*(d+1)
  have low : t+1 ≤ s := by unfold s; rw [Nat.succ_mul,Nat.mul_succ]; omega
  have ds : d*(H+1) ≤ s := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_succ d)
  have sp : 1 ≤ s := by omega
  have r : R ≤ (R+1)*s := le_trans (Nat.le_succ R) (Nat.le_mul_of_pos_right _ sp)
  have step : d*(t+1)*R*(H+1)*2 ≤ s*s*((R+1)*s)*2 := by
    rw [show d*(t+1)*R*(H+1)*2 = d*(H+1)*(t+1)*R*2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ds low) r)
  have per : pathWork t ≤ s^2 * (4*((R+1)*s)) := by
    have sub : s ≤ (R+1)*s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact (path_work t).trans (Nat.mul_le_mul
      ((triple_bound t).trans (Nat.pow_le_pow_left low _)) (by omega))
  have both : denseWork d n R H t + denseWork d R n H t ≤
      R^d * (4*(R+1)*(H+1)^3*(d+1)^3) := by
    refine (Nat.add_le_add (dense_work hn le_rfl) (dense_work le_rfl hn)).trans ?_
    rw [← Nat.mul_add]
    apply Nat.mul_le_mul_left
    refine (Nat.add_le_add step step).trans_eq ?_
    unfold s
    ring
  have common : s^2 * (4*((R+1)*s)) = 4*(R+1)*(H+1)^3*(d+1)^3 := by unfold s;ring
  rw [common] at per
  refine (Nat.add_le_add both (Nat.mul_le_mul_left count per)).trans ?_
  rw [← Nat.add_mul]

/-- Word counts of the expanded support are taken before splitting
coefficient triples. Both dense maps use the unexpanded dimensions. -/
theorem Powered.cost {F : Type} (p : Powered K b k R H) (hn : b*k ≤ R)
    (support : Word d R → Finset F) :
    let count := ∑ w, (support w).card
    let t := p.h*d
    count * triples t ≤ count * (H*d+1)^2 ∧
      vectorWork d (b*k) R H t count ≤
        (R^d + count) * (4*(R+1)*(H+1)^3*(d+1)^3) := by
  have ht := Nat.mul_le_mul_right d p.target
  exact ⟨Nat.mul_le_mul_left _ ((triple_bound _).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right ht 1) _)), vector_work hn ht _⟩

end ThinMatmul.SectionThree
