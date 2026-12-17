import GapCircuit
import StraightUniversal
import StraightReorient

/-! The thin leg may be moved to the middle over the integers.
Only after the transposition do we choose the two input groups. -/
namespace ThinMatmul.Cascade
open Lean.Grind Universal Straight
noncomputable section
universe u v w

def Works {a b c : ℕ} (P : MM a b c) : Prop :=
  ∀ (U : Type u) (V : Type v) (W : Type w) [IntModule U] [IntModule V] [IntModule W],
    ∀ (μ : Biadditive U V W) (x : Grid a b → U) (y : Grid b c → V) (i : Grid a c),
      P.eval μ x y i =
        ((List.finRange b).map (fun j => μ.apply (x (i.1,j)) (y (j,i.2)))).sum

theorem works {a b c : ℕ} {P : MM a b c} (h : P.Correct) : Works.{u,v,w} P :=
  fun _ _ _ _ _ _ => Bilinear.universal h

theorem universal_thin :
    ∃ R K : ℝ, 1 ≤ R ∧ 1 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β < 1/2 →
    ∀ N : ℕ, 2 ≤ N →
      let ε := 1/2-β
      let C := 4*(2:ℝ)^(R*penalty ε)
      ∃ P : MM N ⌊(N:ℝ)^β⌋₊ N, P.Correct ∧ Works.{u,v,w} P ∧
        (P.work:ℝ) ≤ (N:ℝ)^2*C ∧
        (P.products:ℝ) ≤ (N:ℝ)^2*(1+C*(N:ℝ)^(-(ε^3/K))) := by
  obtain ⟨R,K,r,k,h⟩ := below_threshold (δ:=1/2) (by norm_num) le_rfl
  refine ⟨R,K,r,k,?_⟩
  intro β lo hi N hn ε C
  have eq : κ (1/2) = 1/2 := by norm_num [κ]
  have he : 0 < ε := sub_pos.mpr hi
  have small : ε ≤ κ (1/2) := by rw [eq]; exact sub_le_self _ lo
  have data := h (1/2) ε le_rfl (by norm_num) he small N hn
  have e : κ (1/2) - ε = β := by rw [eq]; unfold ε; ring
  rw [e,show 2*(1-1/2:ℝ)=1 by norm_num,show 2*(1/2:ℝ)=1 by norm_num,
    Real.rpow_one,Nat.ceil_natCast] at data
  obtain ⟨P,v,w,p⟩ := data
  classical
  obtain ⟨ok,gates,work⟩ := P.reorient_spec v
  have upper : (⌊(N:ℝ)^β⌋₊:ℝ) ≤ N := by
    apply (Nat.floor_le (by positivity)).trans
    exact Real.rpow_le_self_of_one_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith)
  have one : 1 ≤ (2:ℝ)^(R*penalty ε) := by
    have u : ε ≤ 1 := by rw [eq] at small; linarith
    exact Real.one_le_rpow (by norm_num)
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le r (penalty_one he u)))
  refine ⟨P.reorient,ok,works ok,?_,?_⟩
  · have t := (Nat.cast_le (α:=ℝ)).mpr work
    push_cast at t
    unfold C
    linarith only [w,t,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) N),
      mul_le_mul_of_nonneg_left one (sq_nonneg (N:ℝ))]
  · rw [gates]
    exact p.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (by unfold C; linarith only [one]) (by positivity)) _)
        (sq_nonneg _))

end
end ThinMatmul.Cascade
