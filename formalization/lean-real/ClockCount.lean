import ClockStorage
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Storage

private def fork {a : Layout s j} (b : Layout s j) (e : b = a)
    (tail : ∀ i, Plan s jobs (a.next i) G) :
    {q : Plan s (j::jobs) a.start G // q = Plan.fork a tail} :=
  let start : ∀ h, Plan s jobs (b.next h) G := e.symm ▸ tail
  ⟨(congrArg (fun c : Layout s j => Plan s (j::jobs) c.start G) e).mp (.fork b start),
    by subst b; rfl⟩

def write : {jobs : List Job} → {F G : Shapes s} →
    (p : Plan s jobs F G) → {q : Plan s jobs F G // q = p}
  | _,_,_,.done π perm eq => by
    let f := finite π
    exact ⟨.done f.val (by rw [f.property];exact perm) (by rw [f.property]; exact eq),
      by simp only [f.property]⟩
  | _,_,_,.fork a tail => by
    let b := frame a
    let t := family (fun i => (write (tail i)).val)
    let q := fork b.val b.property t.val
    exact ⟨q.val, q.property.trans (congrArg (Plan.fork a)
      (t.property.trans (funext fun i => (write (tail i)).property)))⟩
  | _,_,_,.sort a tail => ⟨.sort a tail,rfl⟩

def slots : {jobs : List Job} → {F G : Shapes s} → Plan s jobs F G → ℕ
  | _,_,_,.done .. => s+1
  | _,_,_,@Plan.fork _ j _ _ a tail =>
    (j.batch.s+a.t+s+a.t+1) + j.batch.M +
      ((List.finRange j.batch.M).map (fun i => slots (tail i))).sum
  | _,_,_,.sort .. => 0

open SingleRun (ranks)

theorem ranks_pos (l : List Batch) : 0 < ranks l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons b l ih => exact Nat.mul_pos (bin_pos b.fit) ih

theorem ceiling {X : Type} (f : X → ℕ) (t : ℕ) (h : ∀ i, f i ≤ t) (xs : List X) :
    (xs.map f).sum ≤ xs.length * t := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ t]
    exact Nat.add_le_add (h x) ih

theorem slots_le (p : Plan s jobs F G) :
    slots p ≤ (3*s+2)*(jobs.length+1)*ranks (jobs.map Job.batch) := by
  induction p with
  | done =>
    rw [slots]
    change s+1 ≤ (3*s+2)*(0+1)*1
    omega
  | @fork j l G a tail ih =>
    rw [slots]
    let b := ranks (l.map Job.batch)
    let m := j.batch.M
    have hb : 0 < b := ranks_pos _
    have hm : 0 < m := bin_pos j.batch.fit
    have eq := width a.split
    have test := ceiling (fun i => slots (tail i)) _ ih (List.finRange m)
    rw [List.length_finRange] at test
    have first : j.batch.s + a.t + s + a.t + 1 + m ≤ (3*s+2)*(m*b) := by
      have sm : m ≤ m*b := Nat.le_mul_of_pos_right _ hb
      have h₀ : 3*s+1 ≤ (3*s+1)*(m*b) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hb)
      rw [show 3*s+2 = (3*s+1)+1 by omega,Nat.succ_mul]
      omega
    apply (Nat.add_le_add first test).trans
    change (3*s+2)*(m*b) + m*((3*s+2)*(l.length+1)*b) ≤
      (3*s+2)*(l.length+1+1)*(m*b)
    exact le_of_eq (by ring)
  | sort => exact Nat.zero_le _

end Storage
end ThinMatmul.LiveCap.Computed
