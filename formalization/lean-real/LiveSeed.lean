import Adaptive
import LiveFund

/-! The actual ticket has enough room for the largest permitted
frame, with an extra factor n^74 for the quotient at every cut. -/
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

theorem reserve_bound (hn : 513 ≤ n) (hs : 0 < s) :
    2*reserve n s ≤ 2^(22*scale s n) := by
  have e : 3200*ell n*s ≤ scale s n := by
    have t := Nat.mul_le_mul_right s (scale_lower hn (show 0 < 1 by decide))
    exact t.trans_eq (by unfold scale; ring)
  apply (Nat.mul_le_mul_right _ (show 2 ≤ n by omega)).trans
  rw [reserve,← pow_succ']
  apply (Nat.pow_le_pow_left (Population.ell_lower n) _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ ell n * (173*s) := Nat.mul_le_mul_left _ (by omega)
    _ = 173*(ell n*s) := by ring
    _ ≤ 3200*ell n*s := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := e.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem pair_count (hn : 257 ≤ n) (b : List ℕ) :
    (ZeroTilt.pairs n b).length ≤ b.length*n := by
  have e (l : List ℕ) :
      (l.flatMap (fun k => (SingleRun.Trace.bandPairs n k).reverse)).length ≤ l.length*n := by
    induction l with
    | nil => simp
    | cons k l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_reverse,SingleRun.Trace.bandPairs,
        Dyadic.band_length,List.length_cons,Nat.succ_mul,Nat.add_comm]
      have h : Dyadic.visits k (level n) ≤ r n :=
        Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
      exact Nat.add_le_add ih (h.trans (Population.mesh_size hn).2.1)
  exact (e b.reverse).trans_eq (by rw [List.length_reverse])

theorem Site.few (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q) :
    jobs.length ≤ n^20 := by
  have hn := u.hn
  obtain ⟨b₀,eq,le,_,_,size,_⟩ := mark.clock
  have length : u.chunk.length ≤ n := Nat.le_trans (Nat.le_add_left _ _) le
  have count := pair_count (show 257 ≤ n by omega) u.chunk
  conv_lhs at count => rw [eq]
  rw [size]
  refine (Nat.mul_le_mul (show 4 ≤ n by omega) (count.trans (Nat.mul_le_mul_right _ length))).trans ?_
  exact (show n*(n*n) = n^3 by ring).le.trans (Nat.pow_le_pow_right (by omega) (by decide))

private theorem prefix_margin {R H t : ℕ} (le : H*t ≤ R) :
    (H-1)*R ≤ H*(R-t) := by
  rw [Nat.sub_mul,Nat.one_mul,Nat.mul_sub]
  omega

theorem Site.fund (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q) :
    Fund n s jobs V (returned jobs (n^50) V) := by
  have hn := u.hn
  have h : 0 < n := by omega
  have big : 2 ≤ n^50 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
  have cheap : n^50*jobs.length ≤ n^70 :=
    (Nat.mul_le_mul_left _ (u.few mark)).trans_eq (by rw [← pow_add])
  have cheap' := (Nat.mul_le_mul_right jobs.length big).trans cheap
  intro i
  have dv : inputs jobs i ∣ u.space := by
    rw [← (events_spec jobs i).2.2.1]
    exact (u.capacity i (ReaderPolicy.Retention.one n) (Nat.zero_le _)).1
  have budget : 2*(reserve n s * inputs jobs i) ≤ V i := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul (reserve_bound hn u.hs)
      (Nat.le_of_dvd (volume_pos hn _ _ _) dv)).trans (u.large i).2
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
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^50 from Nat.pow_pos h)
    rw [Nat.mul_left_comm]
    refine (Nat.mul_le_mul_left _ e).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm (n^70)]
    exact (Nat.mul_le_mul_right _ (prefix_margin cheap)).trans_eq (by ac_rfl)

end
end ThinMatmul.LiveCap
