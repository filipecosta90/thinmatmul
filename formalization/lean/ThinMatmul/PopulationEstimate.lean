import ThinMatmul.PopulationSchedule

/-!
Numerical conclusion for all the batches in the four-label construction. Work starts
from the resources available after the temporary copy reservation.
The cost bound is sufficient at every prefix, so all the whole-group
floors in the sequence are positive.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic ThinMatmul.MultiState
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n k d : Nat} {u : Dots}

def needed (L : Log K) (n k d : Nat) := reserve L n d (ceiling L n)+costBound L n k d
def dimBound (L : Log K) (n d : Nat) := 8*((n*r n:Nat):K)*slotSlack L n d

def volume (u : Dots) := u.copies*u.side*u.side

theorem log_volume (L : Log K) (a : 0 < u.copies) (b : 0 < u.side) :
    L.ln (volume u:K) = value L u := by
  rw [volume,Semiring.natCast_mul,log_mul L (cast_pos (Nat.mul_pos a b)) (cast_pos b),
    Semiring.natCast_mul,log_mul L (cast_pos a) (cast_pos b),value]
  grind

theorem volume_initial (L : Log K) (a : 0 < u.copies) (b : 0 < u.side) (n d : Nat) :
    L.ln ((volume u * (2^n)^(2*d):Nat):K) =
      value L u + 2*(d:K)*((n:K)*L.ln 2) := by
  have v : 0 < volume u := Nat.mul_pos (Nat.mul_pos a b) b
  have p : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  rw [Semiring.natCast_mul,log_mul L (cast_pos v) (cast_pos (Nat.pow_pos p)),
      log_volume L a b,log_nat_pow L p, log_binary,Semiring.natCast_mul,
      show ((2:Nat):K) = 2 by grind]

theorem jobs_width (L : Log K) (d : Nat) (hn : 2 ≤ n) :
    (d:K)*((n:K)*L.ln 2)/2 ≤ sumOn (widthGain L) (jobs d n) +
      d + (n:K)*r n + 2*(d:K)*(2+(r n:K)) := by
  have h := (mirrored_width L hn d).2.2.2
  rw [jobs,width_sum,r]
  rw [rewards_flip] at h
  grind

/-- Both numerical estimates, in natural log units, for the concrete
integer copy, common side and width dimensions produced by doAll. -/
theorem estimates (L : Log K) (hn : 2 ≤ n) (h : Limits n k d)
    (hu : Funded L u (needed L n k d)) :
    let out := u.doAll (jobs d n) n k
    let loss := L.ln ((volume u*(2^n)^(2*d):Nat):K) - L.ln (volume out:K)
    Funded L out (reserve L n d (ceiling L n)) ∧ out.copies ≤ u.copies ∧
    0 ≤ loss ∧ loss ≤ dimBound L n d ∧
    L.ln (u.width:K) + (d:K)*((n:K)*L.ln 2)/2 ≤
      L.ln (out.width:K) + d + (n:K)*r n + 2*(d:K)*(2+(r n:K)) + costBound L n k d := by
  have charge_le := jobs_charge L d k h.pos
  have full := hu.mono (show reserve L n d (ceiling L n)+
      sumOn (charge L n k d (ceiling L n)) (jobs d n) ≤ needed L n k d by unfold needed; grind)
  obtain ⟨out,le,lo,hi,width⟩ := ledger L h _ (jobs_good L d n) (by grind) full
  rw [jobs_side] at lo hi
  have h₁ := (slot_nonneg L n d).2.2
  have count := cast_le (K:=K) (jobs_length n d)
  rw [Semiring.natCast_mul,show ((4:Nat):K) = 4 by grind] at count
  have e := mul_le_mul_of_nonneg_right count (show 0 ≤ 2*slotSlack L n d by grind)
  rw [show 4*((n*r n:Nat):K)*(2*slotSlack L n d) = dimBound L n d by unfold dimBound; grind] at e
  have hw := jobs_width L d hn
  refine ⟨out,le,?_,?_,?_⟩
  · rw [volume_initial L hu.copies_pos hu.side_pos,log_volume L out.copies_pos out.side_pos]
    exact lo
  · rw [volume_initial L hu.copies_pos hu.side_pos,log_volume L out.copies_pos out.side_pos]
    exact Std.le_trans hi e
  · grind

end ThinMatmul.Population
