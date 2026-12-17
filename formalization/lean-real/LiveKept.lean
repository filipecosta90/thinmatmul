import Adaptive
import LivePay
import LiveSeed
import LiveRectangle

/-! Start on the common multiple at entry, but return the prescribed
dimensions computed using the dot sizes before that initial trim. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}

theorem Site.few_plus (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q) :
    jobs.length+1 ≤ n^20 := by
  have hn := u.hn
  obtain ⟨b₀,eq,le,_,_,size,_⟩ := mark.clock
  have length : u.chunk.length ≤ n := Nat.le_trans (Nat.le_add_left _ _) le
  have count := pair_count (show 257 ≤ n by omega) u.chunk
  conv_lhs at count => rw [eq]
  rw [size]
  have upper := count.trans (Nat.mul_le_mul_right n length)
  have sq : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  refine (show 4*(_ : ℕ)+1 ≤ 5*(n*n) by exact
    (Nat.add_le_add (Nat.mul_le_mul_left 4 upper) sq).trans_eq (by ring)).trans ?_
  exact (Nat.mul_le_mul_right _ (show 5 ≤ n by omega)).trans
    ((show n*(n*n) = n^3 by ring).le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem Site.kept_large (u : Site n d s jobs V) (i : Fin 3) :
    2^(22*scale s n) * u.space ≤ u.kept i := by
  have pos : 0 < u.space := volume_pos u.hn _ _ _
  exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le pos).mpr (u.large i).2)

theorem Site.kept_loss (u : Site n d s jobs V) (i : Fin 3) :
    n^91*(V i-u.kept i) ≤ V i := by
  have c := u.capacity i (ReaderPolicy.Retention.one n) (Nat.zero_le _)
  have step : V i < u.kept i + u.space :=
    (PackedPool.entry_exact (V i) (show 0 < u.space from volume_pos u.hn _ _ _)).2.1
  exact (Nat.mul_le_mul_left _ (show V i-u.kept i ≤ u.space by omega)).trans c.2.1.le

private theorem trim_margin {A B k R H : ℕ} (cheap : H*(k+1) ≤ R)
    (loss : R*(A-B) ≤ A) :
    R*((H-1)*A) ≤ H*((R-k)*B) := by
  have cap : (H-1)*R ≤ H*(R-(k+1)) := by
    rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub]
    omega
  have h : (R-(k+1))*A ≤ (R-k)*B := by
    have le := (Nat.mul_le_mul_right (A-B) (Nat.sub_le R k)).trans loss
    rw [Nat.mul_sub] at le
    rw [show R-(k+1) = R-k-1 by omega,Nat.sub_mul,Nat.one_mul]
    omega
  rw [← Nat.mul_assoc,Nat.mul_comm R]
  exact (Nat.mul_le_mul_right _ cap).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h)

theorem Site.kept_fund (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q) :
    Fund n s jobs u.kept (returned jobs (n^50) V) := by
  have hn := u.hn
  have h : 0 < n := by omega
  have big : 2 ≤ n^50 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  have cheap : n^50*(jobs.length+1) ≤ n^70 :=
    (Nat.mul_le_mul_left _ (u.few_plus mark)).trans_eq (by rw [← pow_add])
  have cheap' := (Nat.mul_le_mul_right _ big).trans cheap
  intro i
  have budget : 2*(reserve n s * inputs jobs i) ≤ u.kept i := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul (reserve_bound hn u.hs)
      (Nat.le_of_dvd (volume_pos hn _ _ _) (u.spaces i).1)).trans (u.kept_large i)
  constructor
  · refine (Nat.mul_le_mul_right _ (show n^70 ≤ (n^70-jobs.length)*2 by omega)).trans ?_
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ budget
  · have hf := (PackedPool.positive (events_spec jobs i).1).1
    have le := (PackedPool.crop_floor (Nat.pow_pos h : 0 < n^50) hf (V i)
      (PackedPool.output (events jobs i))).1
    have e : n^50*(returned jobs (n^50) V i * inputs jobs i) ≤
        (n^50-1) * (V i * outputs jobs i) := by
      rw [← (events_spec jobs i).2.2.1,← (events_spec jobs i).2.2.2,Nat.mul_comm
        (returned jobs (n^50) V i),← Nat.mul_assoc]
      exact le
    have loss := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h
      (by decide : 70 ≤ 91))).trans (u.kept_loss i)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^50 from Nat.pow_pos h)
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left _ e).trans ?_
    rw [← Nat.mul_assoc (n^50-1),← Nat.mul_assoc (n^70),← Nat.mul_assoc (n^50)]
    exact Nat.mul_le_mul_right _ (trim_margin cheap loss)

end
end ThinMatmul.LiveCap
