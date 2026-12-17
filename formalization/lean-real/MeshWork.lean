import MeshBudget

/-! Uniform circuit work bound over every accepted script. A batch fee
dominates the bounded arithmetic tape, including all copies of the terminal
formula. The script arguments include the actual dyadic batch volume. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale Straight WordRAM ShortListScale
open Population (ell r)
variable {n d M a b c : ℕ} {ad : Filtered 150001}

namespace Script

theorem work_degree {K : ℕ} (hk : 6000010≤K)
    (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M) :
    p.run.P.work ≤ (M+2)^(K*p.length) := by
  induction p with
  | direct a b c =>
    rw [args] at small
    rw [run,Built.direct_cost,length,mul_one]
    exact seed_direct (by omega) (small _ (by simp)) (small _ (by simp)) (small _ (by simp))
  | @tile a b c d e f i j k w hd hf aa bb cc ih =>
    rw [args] at small
    have r := ih (fun x hx => small _ (List.mem_append_right _ hx))
    rw [tile_work,length]
    exact seed_tile (by omega) _ r (small _ (by simp)) (small _ (by simp))
      (small _ (by simp)) (small _ (by simp)) (small _ (by simp))
  | @orient a b c i j k w h ih =>
    rw [args] at small
    have r := ih (fun x hx => small _ (List.mem_append_right _ hx))
    rw [length]
    refine (orient_work w h).trans ?_
    exact seed_orient (by omega) _ r (small _ (by simp)) (small _ (by simp))
  | @batch a b c n d B s w ha hb hc u ok hn hd ih =>
    rw [args] at small
    have r := ih (fun x hx => small _ (List.mem_append_right _ hx))
    have cap : 2^(n*d) ≤ M := small _ (by simp)
    have cut : ScanCost.cutoff w.run.P.products u.num ≤ w.run.P.work :=
      (ScanCost.cutoff_le_iff u.num_pos).mpr
        (le_trans (show w.run.P.products ≤ w.run.P.work by unfold Bilinear.work;omega)
          (Nat.le_mul_of_pos_right _ u.num_pos))
    have fuel' := fuel_degree (K:=K-1) (by omega) hn cap
    have tape : (Engine.circuit u hn hd).work ≤ (M+2)^(K-1) :=
      (Engine.circuit_spec u hn hd).2.trans fuel'
    rw [length]
    exact (batch_work w ha hb hc u ok hn hd).trans
      (seed_batch (by omega) _ r (small _ (by simp)) (small _ (by simp))
      (small _ (by simp)) cut tape)

theorem work_bound (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M) :
    p.run.P.work ≤ (M+2)^(6000010*p.length) :=
  work_degree le_rfl p small

theorem work_of_length (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M)
    {k : ℕ} (bound : 6000010*p.length≤k) : p.run.P.work ≤ (M+2)^k :=
  (p.work_bound small).trans (Nat.pow_le_pow_right (by omega) bound)

theorem work_eleven (p : Script 150001 ad a b c) (small : ∀ j∈p.args, j≤M)
    (len : p.length≤11) : p.run.P.work ≤ (M+2)^66000110 :=
  p.work_of_length small (by omega)

end Script
end ThinMatmul.Aspect.Mesh
