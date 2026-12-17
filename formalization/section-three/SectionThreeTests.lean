import SectionThreeCompleteScan

/-! Count all circuit calls, including the two signs of the score. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
namespace ThinMatmul.SectionThree
open Finset
open scoped Classical
variable {R b q t d : ℕ} {W : ℝ}

theorem tests_charge (v : Bool → ℕ)
    (cap : ∀ z, 2*(tests R (b^2) q:ℝ)*(v z:ℝ) ≤ W*t*((b^2:ℕ):ℝ)^d) :
    (∑ j : Bool × (Fin (b^2) ↪o Fin R) × Bool × Fin (q+1), 8*v j.1) ≤
      t*(b^d*b^d)*(8*⌈W⌉₊) := by
  have pay : tests R (b^2) q * (v true + v false) ≤ t*(b^d*b^d)*⌈W⌉₊ := by
    have up := mul_le_mul_of_nonneg_right (Nat.le_ceil W)
      (by positivity : 0 ≤ (t:ℝ)*((b^2:ℕ):ℝ)^d)
    apply Nat.cast_le (α:=ℝ) |>.mp
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add]
    rw [← sq,← pow_mul, Nat.mul_comm d 2, pow_mul]
    rw [Nat.cast_pow] at up
    have h := cap true
    have g := cap false
    rw [Nat.cast_pow] at h g
    linarith only [up,h,g]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,smul_eq_mul]
  unfold tests at pay
  exact (show _ = 8 * (Fintype.card (Fin (b^2) ↪o Fin R)*(2*(q+1))*(v true + v false))
    by ring).le.trans ((Nat.mul_le_mul_left 8 pay).trans_eq (by ring))

open Polynomial GroupedRect SharedScan
noncomputable section
variable {K : Type} [Field K] {k H g : ℕ} {L η c : ℝ}

theorem all_tests (S : Short K b k R H d g q L η c W) (t : ℕ) (ht : d ≤ t)
    (I : Type) (A : Bank K I) (X : (I → K) → Fin t → Word d (b^2) → K)
    (ins : ∀ n z, A.Has (fun x => X x n z)) :
    A.Builds (t * (b^d*b^d) * (8*⌈W⌉₊))
      (fun F => ∀ (n : Fin t) (i : Fin (extras R (b^2) d g q H)), F.Has (fun x =>
        let v := (Expansion.slot R (b^2) d g q H).symm i
        (S.formula.bank.read g v.1.val (fun z => C (X x n z))).coeff v.2.val)) := by
  obtain ⟨_,γ,s,_,_,cover,run⟩ := S.scans
  let sign : Bool → ℝ := fun z => if z then 1 else -1
  have each (z : Bool) := run (sign z) (by cases z <;> simp [sign])
  choose packs ok using each
  let J := Bool × (Fin (b^2) ↪o Fin R) × Bool × Fin (q+1)
  let v (z : Bool) := bill S.hd (s (sign z)) (b^2) t γ (packs z)
    (fun _ j => layerWork (b^2) (b^2) (H+H) j) (d*(H+H)+1)
  let M := fun (j : J) => S.formula.bank.matrix (d:=d) g j.2.1 j.2.2.1 j.2.2.2.val
  let done := fun (B : Bank K I) (j : J) => Answers X (M j) (s (sign j.1)) γ (H+H) B
  obtain ⟨F,cost,keep,out⟩ := collect A (fun j : J => 8*v j.1) done
    (fun _ _ keep _ havej n r h k le => keep _ (havej n r h k le))
    (fun j B keep => complete_scan B S.hd S.hm (s (sign j.1)) (packs j.1)
      (M j) (S.formula.bank.matrix_degree g j.2.1 j.2.2.1 j.2.2.2.val) X (fun n z => keep _ (ins n z))
        (fun r h => ((ok j.1 t ht).2 j.2.1 j.2.2.1 j.2.2.2.val (Nat.le_of_lt_succ j.2.2.2.isLt) r h).1))
  refine ⟨F,cost.trans (Nat.add_le_add_left (tests_charge (R:=R) (q:=q) (d:=d) v (fun z => (ok z t ht).1)) _),keep,?_⟩
  intro n i
  let u := (Expansion.slot R (b^2) d g q H).symm i
  let e := u.1.val
  have mem : e ∈ rows R (b^2) d g q := u.1.property
  have parts : e.2.2.1 ≤ q ∧ e.2.2.2 ∈ tails (b^2) d g := by
    simpa only [rows,mem_product,mem_univ,true_and,mem_range,Nat.lt_succ_iff] using mem
  obtain ⟨σ,hσ,high⟩ := cover _ parts.2
  have exists_sign : ∃ z, sign z = σ := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with h | h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  obtain ⟨z,rfl⟩ := exists_sign
  let j : J := (z,e.1,e.2.1,⟨e.2.2.1,Nat.lt_succ_of_le parts.1⟩)
  simp only [Factors.read_eq]
  exact out j n e.2.2.2 high u.2.val (Nat.le_of_lt_succ u.2.isLt)

end
end ThinMatmul.SectionThree
