import TiltFunding
import TiltDebt
import TiltBillSum

/-! Charge the held-axis divergence once per group. -/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell ell_pos)
open PackedHistory (Batch width)
noncomputable section
variable {n d s μ : ℕ} {ρ : ℝ}

private theorem tilt_expense (n : ℕ) (bands : List ℕ) (l : List Batch) :
    (columnBits n l:ℝ) + 7*ell n*l.length + 2*((bands.length:ℝ)+1)+1 ≤
      (expense n bands l:ℝ) := by
  have h : 1 ≤ (ell n:ℝ) := by exact_mod_cast ell_pos n
  unfold columnBits expense
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) l.length)]

theorem tilt_cost [Fact (μ^2 ≤ n)] (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) {bands : List ℕ} (mem : bands ∈ mesh n)
    :
    receiptCost (size 29 n s) (receipt T i bands) ≤ (fee T bands:ℝ) + ZeroTilt.tiltBill T i bands := by
  have small : admissible n (T.group bands) := by
    intro b hb
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
    exact (T.interval_width (by omega) Fact.out hs h).1.trans (hs.trans (radix_size n).2)
  obtain ⟨pos,h⟩ := settle_log T i hn roots mem
  have dp := dot_pos n (T.group bands) i
  have cap := dot_log small i
  have le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have de := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le
    (show 0 ≤ 7*(ell n:ℝ) by positivity)) (Nat.cast_nonneg (α:=ℝ) (T.group bands).length)
  unfold fee
  apply le_trans _ (add_le_add_left (tilt_expense n bands (T.group bands)) _)
  rw [receiptCost,receipt_return T i hn roots mem,Nat.cast_mul,log_mul (by positivity) (by positivity),
    show (receipt T i bands).score = ZeroTilt.paid T i bands by rfl]
  have eq : ((blocks T i bands).map Pool.credit).sum +
      log (ranks (held i (T.group bands)):ℝ) =
      ZeroTilt.paid T i bands - ZeroTilt.debt T i bands :=
    ZeroTilt.pooled_group T i bands (ZeroTilt.moves T i)
      (fun q h j => (ZeroTilt.prescribed T i q h j).2.2)
  have balance := ZeroTilt.tilt_debt_bound T i bands hn Fact.out hs
  have pos := ZeroTilt.tilt_nonneg T i bands hn Fact.out
  rw [add_right_comm _ 1]
  apply add_le_add _ le
  rw [abs_le]
  constructor <;> linarith only [eq,pos,balance.1,balance.2,de,abs_le.mp h,abs_le.mp cap]


variable [Fact (μ^2 ≤ n)]

theorem tilt_bills (T : Trace s n μ) (i : Fin 3) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (roots : 0 < s) (hs : s ≤ 2*d) :
    bill (size 29 n s) (receipts T i) ≤ (820:ℝ)*d := by
  have upper : ((((mesh n).reverse.map (fee T)).sum:ℕ):ℝ) ≤ 800*d := by
    exact_mod_cast total_fees T hn hd hu hs
  have debt := ZeroTilt.tilt_le T i hn Fact.out
  have small : (s:ℝ) ≤ 2*d := by exact_mod_cast hs
  rw [bill,receipts,List.map_map]
  apply le_trans _ (show ((((mesh n).reverse.map (fee T)).sum:ℕ):ℝ) +
    ((mesh n).reverse.map (ZeroTilt.tiltBill T i)).sum ≤ (820:ℝ)*d by linarith)
  generalize eq : (mesh n).reverse = ls
  have mem : ∀ b ∈ ls, b ∈ mesh n := fun b h => List.mem_reverse.mp (eq.symm ▸ h)
  clear eq
  induction ls with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,Function.comp_apply]
    rw [add_add_add_comm]
    exact add_le_add (tilt_cost T i hn roots (by omega) (mem _ List.mem_cons_self))
      (ih fun c hc => mem _ (List.mem_cons_of_mem _ hc))

theorem fund_receipts (T : Trace s n μ) (h : TiltGains.Balanced ρ T) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (roots : 0 < s) (hs : s ≤ 2*d)
    (i : Fin 3) : Bounds 29 820 n d s (TiltGains.rate ρ n μ i) (receipts T i) := by
  constructor
  · exact tilt_bills T i hn hd hu roots hs
  · rw [receipt_scores,ZeroTilt.sum_paid T i hn]
    apply (h i).trans
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem fund_plans (a : Three n d μ) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (h : TiltGains.Balanced ρ a.a ∧ TiltGains.Balanced ρ a.b ∧ TiltGains.Balanced ρ a.c) (i : Fin 3) :
    Good (plans a i) 29 820 n d (TiltGains.rate ρ n μ i) := by
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  obtain ⟨p,q,_,e,g⟩ := partition (by omega) nd
  exact ⟨fund_receipts a.a h.1 hn hd hu p (by omega) i,
    fund_receipts a.b h.2.1 hn hd hu (by omega) (by omega) i,
    fund_receipts a.c h.2.2 hn hd hu (by omega) (by omega) i⟩


end
end ThinMatmul.RunLoans
