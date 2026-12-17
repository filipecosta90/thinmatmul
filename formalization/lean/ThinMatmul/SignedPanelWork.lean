import ThinMatmul.SignedSeparate

/-!
# Narrow panels with signed linear maps

Both scan choices use a single multiplication plan. The shared
realization carries a sparse addition circuit for each decoder,
together with the reverse circuit, even though the mathematical
description of the scan indexes the decoder by its coefficients.
-/
namespace ThinMatmul.Panel
open Lean.Grind
universe u
variable {a b Q s v : Nat}

theorem Batch.Ready.length_bound {B : Batch Q s v} (r : B.Ready)
    (left : Q*s ≤ a) (right : s ≤ b) : B.d ≤ (min a b).log2 := by
  have h : s ≤ min a b := Nat.le_min.mpr
    ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ B.pq) left,right⟩
  apply (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le B.ps h))).mpr
  apply Nat.le_trans _ h
  conv => rhs; rw [B.side,r.alphaSize,← Nat.pow_mul]
  have := r.size
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem signed_panel (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) :
    ∃ P : Plan a b v, P.products*v ≤ a*b*(v+15) ∧
      ∀ {K : Type u} [CommRing K], ∃ F : Fast K P,
        F.Valid ∧ F.Signed ∧ P.Correct K ∧
        F.work ≤ 100000000000*a*b ∧ F.eval = P.eval ∧
        P.separateWork K ≤ 500*((min a b).log2+1)*a*b ∧ P.separate = P.eval (K := K) := by
  by_cases small : v < 4
  · refine ⟨.direct,?_,?_⟩
    · rw [Plan.products,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
      omega
    · intro K _
      refine ⟨.direct,True.intro,True.intro,Plan.correct _ _,?_,rfl,?_,rfl⟩
      · rw [Fast.work,Nat.mul_assoc 100000000000]
        have := Nat.mul_le_mul_left (a*b) (Nat.le_of_lt small)
        omega
      · rw [Plan.separateWork,Nat.mul_assoc _ a b,Nat.mul_assoc 500]
        have := Nat.mul_le_mul_left (a*b) (Nat.le_of_lt small)
        have := Nat.le_mul_of_pos_left (a*b) (show 0 < (min a b).log2+1 by omega)
        omega
  have base : 2 ≤ v.log2 := Nat.le_of_not_lt (fun h =>
    small ((Nat.log2_lt (Nat.ne_of_gt hv)).mp h))
  let m := v.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have room : v ≤ 2^m := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨B,r⟩ := ready_batch (p := p) (s := s) (Q := Q) (d := d) (t := t)
    rfl hv (Nat.succ_pos _) room rfl rfl rfl rfl
  have fit : Q*s*v ≤ v^262144 := batch_fit (n := v) (p := p) (m := m) (d := d) (t := t)
    rfl base rfl rfl rfl rfl rfl
  have sub : s*v ≤ Q*s*v := by
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (s*v) B.pq
  have left := Nat.le_trans fit ha
  have right := Nat.le_trans sub (Nat.le_trans fit hb)
  have l := Nat.le_trans (Nat.le_mul_of_pos_right _ hv) left
  have h := Nat.le_trans (Nat.le_mul_of_pos_right _ hv) right
  refine ⟨.tiled B,tiled_bound B left right r.budget,?_⟩
  intro K _
  obtain ⟨P,ok,sg⟩ := r.signed_codes (K := K)
  have valid : (Fast.tiled B P : Fast K (Plan.tiled B : Plan a b v)).Valid := ⟨r,ok⟩
  refine ⟨.tiled B P, valid, sg, Plan.correct _ _, fast_tiled_work B P r ok l h,
    Fast.eval_eq _ valid,?_,Plan.separate_correct _ _ valid⟩
  apply Nat.le_trans (B.separate_tiled_work r l h)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.le_succ_of_le (r.length_bound l h))))

end ThinMatmul.Panel
