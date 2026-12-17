import RunAreaTotal
import TiltTrace
import TiltDebt
import Adaptive

/-! Area on X in the presence of tilt. The two lateral debts are
kept separate through the induction and charged together on the full
run, using the exact number of times that X is read. -/

set_option autoImplicit false

namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell ell_pos)
open ShortListScale (Φ)
open ZeroTilt (tiltBill)
noncomputable section
variable {n s M d I : ℕ}

variable {bands : List ℕ} {V X Y : ℕ}

theorem tilt_receive_log (T : Trace s n M) (i : Fin 3) (hn : 257 ≤ n) (hm : M^2 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) (mem : bands ∈ mesh n) (fit : size 29 n s ≤ V) :
    let W := step (size 29 n s) V (receipt T i bands)
    0 < W ∧ log (V:ℝ) + ZeroTilt.paid T i bands + offset n i (T.group bands) ≤
      log (W:ℝ) + (7*(ell n:ℝ)*(T.group bands).length + 2*bands.length+3) + tiltBill T i bands := by
  have h := step_log (receipt T i bands) (by unfold size; positivity) fit
  refine ⟨h.1,?_⟩
  have floor : log (V:ℝ) + (log ((receipt T i bands).returned:ℝ) - log (size 29 n s:ℝ)) ≤
      log (step (size 29 n s) V (receipt T i bands):ℝ) + 1 := by
    let g := receipt T i bands
    let L := size 29 n s
    have lp : 0 < L := Nat.two_pow_pos _
    have q : 0 < V/L := Nat.div_pos fit lp
    have b : V ≤ 2*(L*(V/L)) := by
      have := Nat.div_add_mod V L
      have := Nat.mod_lt V lp
      have := Nat.le_mul_of_pos_right L q
      omega
    have p := lp.trans_le fit
    have low := log_le_log (by positivity : (0:ℝ) < V)
      (by exact_mod_cast b : (V:ℝ) ≤ 2*((L:ℝ)*((V/L:ℕ):ℝ)))
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at low
    change log (V:ℝ) + (log (g.returned:ℝ) - log (L:ℝ)) ≤ log (step L V g:ℝ) + 1
    have := g.positive
    rw [step,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have : Fact (M^2 ≤ n) := ⟨hm⟩
  obtain ⟨p,e⟩ := settle_log T i hn roots mem
  have dp := dot_pos n (T.group bands) i
  rw [receipt_return T i hn roots mem,Nat.cast_mul,log_mul (by positivity) (by positivity)] at floor
  have eq : ((blocks T i bands).map Pool.credit).sum +
      log (ranks (held i (T.group bands)):ℝ) =
      ZeroTilt.paid T i bands - ZeroTilt.debt T i bands :=
    ZeroTilt.pooled_group T i bands (ZeroTilt.moves T i)
      (fun q h j => (ZeroTilt.prescribed T i q h j).2.2)
  have de := (ZeroTilt.tilt_debt_bound T i bands hn hm hs).2
  have lg : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pay := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lg
    (show 0 ≤ 7*(ell n:ℝ) by positivity)) (Nat.cast_nonneg (α:=ℝ) (T.group bands).length)
  unfold offset
  linarith only [floor,(abs_le.mp e).1,eq,de,pay]

def tilt_areaCharge (T : Trace s n M) (bands : List ℕ) :=
  551*((T.group bands).length*ell n) + 4*bands.length + 8

theorem tilt_group_area (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (mem : bands ∈ mesh n) (fit : price n (T.group bands) ≤ I)
    (x : size 29 n s ≤ X) (y : size 29 n s ≤ Y) :
    let J := issued n I (T.group bands)
    let U := step (size 29 n s) X (receipt T 1 bands)
    let V := step (size 29 n s) Y (receipt T 2 bands)
    0 < J ∧ 0 < U ∧ 0 < V ∧
    area I X Y + ZeroTilt.paid T 1 bands + ZeroTilt.paid T 2 bands ≤
      area J U V + (tilt_areaCharge T bands:ℝ) + tiltBill T 1 bands + tiltBill T 2 bands := by
  have small : ∀ b ∈ T.group bands, b.s ≤ 2*n^5 := by
    intro b hb
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hb
    exact (T.interval_width (by omega) hm hs h).1.trans hs
  obtain ⟨pj,hi⟩ := issued_log hn small fit
  obtain ⟨pu,hx⟩ := tilt_receive_log T 1 hn hm roots hs mem x
  obtain ⟨pv,hy⟩ := tilt_receive_log T 2 hn hm roots hs mem y
  refine ⟨pj,pu,pv,?_⟩
  unfold area tilt_areaCharge
  push_cast
  linarith only [hi,hx,hy]

theorem tilt_partial_area (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (gs : List (List ℕ)) (mem : ∀ b ∈ gs, b ∈ mesh n) (fit : ready n I (gs.map T.group))
    (x : funded (size 29 n s) X (gs.map (receipt T 1)))
    (y : funded (size 29 n s) Y (gs.map (receipt T 2))) :
    area I X Y + (gs.map (ZeroTilt.paid T 1)).sum + (gs.map (ZeroTilt.paid T 2)).sum ≤
      area (run n I (gs.map T.group)) (close (size 29 n s) X (gs.map (receipt T 1)))
        (close (size 29 n s) Y (gs.map (receipt T 2))) + ((gs.map (tilt_areaCharge T)).sum:ℝ) +
        (gs.map (tiltBill T 1)).sum + (gs.map (tiltBill T 2)).sum := by
  induction gs generalizing I X Y with
  | nil => simp [run,close]
  | cons bands gs ih =>
    have before := (tilt_group_area T hn hm roots hs (mem _ List.mem_cons_self) fit.1 x.1 y.1).2.2.2
    have after := ih (fun _ h => mem _ (List.mem_cons_of_mem _ h)) fit.2 x.2 y.2
    simp only [List.map_cons,List.sum_cons,run,close,Nat.cast_add]
    linarith only [before,after]

private theorem tilt_all_charges (T : Trace s n M) (gs : List (List ℕ)) :
    (gs.map (tilt_areaCharge T)).sum =
      551*(moves (gs.map T.group)*ell n) + 4*gs.flatten.length + 8*gs.length := by
  induction gs with
  | nil => simp [moves]
  | cons b gs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [tilt_areaCharge,moves,List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    ring

theorem tilt_area_price (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (hs : s ≤ 2*n^5) :
    ((mesh n).reverse.map (tilt_areaCharge T)).sum ≤ 3330*(n*r n*ell n) := by
  obtain ⟨_,moves,_,num⟩ := T.aggregate hn hm hs
  have hp := (Population.mesh_size hn).1
  have len : (mesh n).reverse.flatten.length = n := by
    rw [List.length_flatten,List.map_reverse,List.sum_reverse,← List.length_flatten,
      mesh,BlockVariance.groups_flat (Nat.mul_pos hp (ell_pos _)),List.length_range]
  have room : n ≤ n*r n*ell n := (Nat.le_mul_of_pos_right _ hp).trans
    (Nat.le_mul_of_pos_right _ (ell_pos _))
  have count := Nat.mul_le_mul_right (ell n) moves
  rw [Nat.mul_left_comm n 6,Nat.mul_assoc 6] at count
  rw [tilt_all_charges,len,← List.length_map (f:=T.group) (as:=(mesh n).reverse)]
  change 551*(SingleRun.moves T.lists*ell n) + 4*n + 8*T.lists.length ≤ _
  omega

theorem tilt_run_area (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (roots : 0 < s) (hs : s ≤ 2*n^5)
    (fit : ready n I T.lists) (x : funded (size 29 n s) X (receipts T 1))
    (y : funded (size 29 n s) Y (receipts T 2)) :
    area I X Y + TiltGains.onTrace 1 T + TiltGains.onTrace 2 T ≤
      area (run n I T.lists) (close (size 29 n s) X (receipts T 1))
        (close (size 29 n s) Y (receipts T 2)) + 3330*((n:ℝ)*r n*ell n) +
      SharpGains.total (M/(n:ℝ)) T.plan (Dyadic.schedule (Dyadic.level n) n) := by
  have bill : ((((mesh n).reverse.map (tilt_areaCharge T)).sum:ℕ):ℝ) ≤ 3330*((n:ℝ)*r n*ell n) := by
    exact_mod_cast tilt_area_price T hn hm hs
  have b := tilt_partial_area T hn hm roots hs (mesh n).reverse (fun _ h => List.mem_reverse.mp h) fit x y
  rw [ZeroTilt.sum_paid T 1 hn,ZeroTilt.sum_paid T 2 hn] at b
  rw [← ZeroTilt.tilt_X T hn]
  rw [← add_assoc]
  exact b.trans (add_le_add_left (add_le_add_left (add_le_add_right bill _) _) _)

end
end ThinMatmul.RunLoans
