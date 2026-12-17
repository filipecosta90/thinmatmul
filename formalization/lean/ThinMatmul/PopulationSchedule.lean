import ThinMatmul.PopulationLedger

/-!
All mirrored jobs on the dyadic schedule. Each first-move ordinary
output contributes to the shrinkage of X, and every second-move X
output does too. Their count is exactly d per family per pair.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n k d : Nat} {L : Log K} {R : K} {a : Turn}

def jobs (d n : Nat) := (turns d (schedule (level n) n)).flatMap Turn.jobs
def r (n : Nat) := 2^level n
def ceiling (L : Log K) (n : Nat) := L.ln ((4*r n:Nat):K)

theorem turn_side_gain (L : Log K) (h : a.step.Valid) :
    sumOn (sideGain L) a.jobs = 2*(a.v.total:K)*Gains.step L (frac K a.step) := by
  have hy := first_fits h.1 a.v.y
  have hz := first_fits h.1 a.v.z
  unfold Counts.Fits at hy hz
  have count : a.middle.x + (a.v.z-(first a.step.u a.v.z).exchange) +
      (a.v.y-(first a.step.u a.v.y).exchange) = a.v.total := by
    unfold Turn.middle mid Pop.total Pop.outside
    simp only
    omega
  have c := congrArg (fun i : Nat => (i:K)) count
  simp only [Semiring.natCast_add] at c
  rw [cast_sub (by omega),cast_sub (by omega)] at c
  simp only [sumOn,Turn.jobs,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
    sideGain,Turn.secondOther,Turn.secondX,Turn.firstY,Turn.firstZ,
    Bool.false_eq_true,ite_false,ite_true,earned,counts]
  grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem turn_width_gain (L : Log K) (a : Turn) :
    sumOn (widthGain L) a.jobs = 2*reward L a := by
  simp only [sumOn,Turn.jobs,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
    widthGain,Turn.secondOther,Turn.secondX,Turn.firstY,Turn.firstZ,
    Bool.false_eq_true,ite_false,ite_true,earned,reward]
  grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem turn_charge (L : Log K) (n k d : Nat) (R : K) (a : Turn) :
    sumOn (charge L n k d R) a.jobs = 8*cost L n k d R (frac K a.step) := by
  simp only [sumOn,Turn.jobs,List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,
    charge,Turn.secondOther,Turn.secondX,Turn.firstY,Turn.firstZ]
  grind

theorem Run.side_sum (L : Log K) {v w : Pop} {l : List Turn} (h : Run v l w) :
    sumOn (sideGain L) (l.flatMap Turn.jobs) =
      2*(v.total:K)*duration L (times K (l.map Turn.step)) := by
  induction h with
  | nil => simp only [sumOn,List.flatMap_nil,List.map_nil,List.sum_nil,duration,times]; grind
  | @cons l a prev ok _ ih =>
    rw [List.flatMap_cons,sumOn_append,turn_side_gain L ok,prev.total,ih]
    simp only [duration,times,List.map_cons,List.sum_cons]
    grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem width_sum (L : Log K) (l : List Turn) :
    sumOn (widthGain L) (l.flatMap Turn.jobs) = 2*rewards L l := by
  induction l with
  | nil => simp only [sumOn,List.flatMap_nil,List.map_nil,List.sum_nil,rewards]; grind
  | cons a l ih =>
    rw [List.flatMap_cons,sumOn_append,turn_width_gain L,ih]
    simp only [rewards,List.map_cons,List.sum_cons]
    grind

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem charge_sum (L : Log K) (n k d : Nat) (R : K) (l : List Turn) :
    sumOn (charge L n k d R) (l.flatMap Turn.jobs) =
      8*((l.length:K)*slotSlack L n d + digitRate R d n k*duration L (times K (l.map Turn.step))) := by
  induction l with
  | nil =>
    simp only [sumOn,List.flatMap_nil,List.map_nil,List.sum_nil,List.length_nil,duration,times,
      Semiring.natCast_zero]
    grind
  | cons a l ih =>
    rw [List.flatMap_cons,sumOn_append,turn_charge L,ih]
    simp only [duration,times,List.map_cons,List.sum_cons,List.length_cons,Semiring.natCast_succ,cost]
    grind

theorem Run.sizes {v w : Pop} {l : List Turn} (h : Run v l w) (b : Turn) (hb : b ∈ l) :
    b.step.Valid ∧ b.v.total = v.total := by
  induction h with
  | nil => contradiction
  | cons prev ok _ ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨ok,prev.total⟩
    · exact ih hb

theorem jobs_good (L : Log K) (d n : Nat) :
    ∀ J ∈ jobs d n, Good L d (ceiling L n) J := by
  intro J hJ
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hJ
  obtain ⟨run,m⟩ := generated d (path (level n) n)
  obtain ⟨ok,c⟩ := run.sizes a ha
  obtain ⟨e,hs⟩ := Turn.sizes ok J (Turn.jobs_mem h)
  rw [c,show (initial d).total = d by simp [initial,Pop.total,Pop.outside]] at hs
  have mem : a.step ∈ schedule (level n) n := by
    rw [← m]
    exact List.mem_map_of_mem ha
  have hu := (ordered (level n) n).2 _ mem
  have hv : visits n (level n) ≤ r n := Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have v : J.move.Valid := e ▸ ok
  obtain ⟨mp,_,mh⟩ := mult_range v J.early
  have he : J.move.u = a.step.u := congrArg Pair.u e
  refine ⟨v,hs,?_⟩
  exact log_mono L (cast_pos (by omega)) (cast_le (show mult J.move J.early ≤ 4*r n by omega))

theorem jobs_length (n d : Nat) : (jobs d n).length ≤ 4*(n*r n) := by
  have e (l : List Turn) : (l.flatMap Turn.jobs).length = 4*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      simp [Turn.jobs]
      omega
  have h := congrArg List.length (generated d (path (level n) n)).2
  rw [List.length_map] at h
  rw [jobs,e,h]
  exact Nat.mul_le_mul_left _ (steps _ _)

theorem jobs_side (L : Log K) (d n : Nat) :
    sumOn (sideGain L) (jobs d n) = 2*(d:K)*((n:K)*L.ln 2) := by
  obtain ⟨run,m⟩ := generated d (path (level n) n)
  rw [jobs,run.side_sum L,m,exact_duration L,show (initial d).total = d by
    simp [initial,Pop.total,Pop.outside]]

def costBound (L : Log K) (n k d : Nat) :=
  8*(((n*r n:Nat):K)*slotSlack L n d + (k:K)*((15+3*ceiling L n)*d)*L.ln 2)

theorem jobs_charge (L : Log K) (d k : Nat) (hn : 0 < n) :
    sumOn (charge L n k d (ceiling L n)) (jobs d n) ≤ costBound L n k d := by
  obtain ⟨_,m⟩ := generated d (path (level n) n)
  have h := congrArg List.length m
  rw [List.length_map] at h
  rw [jobs,charge_sum L,m,h,exact_duration L,costBound]
  have hn' := cast_pos (K:=K) hn
  rw [show digitRate (ceiling L n) d n k*((n:K)*L.ln 2) =
    (k:K)*((15+3*ceiling L n)*d)*L.ln 2 by unfold digitRate; grind]
  have e := mul_le_mul_of_nonneg_right (cast_le (K:=K) (steps (level n) n))
    (slot_nonneg L n d).2.2
  unfold r
  grind

end ThinMatmul.Population
