import WindowSelectSweep

/-! Each rank is visited exactly once at a successful fork. Renewals
consume a tick but do not multiply the fan. No count of failed
outer retries or dummy branches enters the recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan)
open SingleRun (ranks)
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W : Dots} {q : Plan s jobs F G} {a : RunClock.Config}

def amount (s : ℕ) : ℕ → List Stamp → List (List Stamp) → List Job → ℕ
  | 0,_,_,_ => 0
  | _+1,[],[],_ => inspect s
  | k+1,[],l::ls,jobs => inspect s + amount s k l ls jobs
  | k+1,_::es,ls,j::jobs => inspect s + j.batch.M*(link s + amount s k es ls jobs)
  | _+1,_::_,_,[] => 0

theorem sum_same {k v : ℕ} (f : Fin k → ℕ) (h : ∀ i, f i = v) :
    (List.ofFn f).sum = k*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.sum_cons,h,ih _ (fun i => h i.succ),Nat.succ_mul,add_comm]

theorem cost_eq (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots)
    (fuel : ℕ) (rs : List Stamp) (ws : List (List Stamp))
    (q : Plan s jobs F G) (x : Board s n ws.length (rs ++ ws.flatten) V)
    (hit : (sweep hm hn a W fuel rs ws q x).1.isSome) :
    (sweep hm hn a W fuel rs ws q x).2 = amount s fuel rs ws jobs := by
  induction fuel generalizing jobs F G V rs ws with
  | zero => contradiction
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases q with
        | fork | sort => contradiction
        | done => rw [sweep,amount]; split <;> rfl
      | cons e es =>
        simp only [sweep,Option.isSome_map] at hit
        rw [sweep,amount]
        exact congrArg (inspect s + ·) (ih _ _ _ _ hit)
    | cons e es =>
      cases q with
      | done | sort => contradiction
      | @fork j l G b t =>
        simp only [sweep,Memo.read_eq] at hit ⊢
        split at hit <;> [rename_i stamp;contradiction]
        split at hit <;> [rename_i small;contradiction]
        split at hit <;> [rename_i hi;contradiction]
        split at hit <;> [rename_i ok;contradiction]
        rw [dite_eq_left stamp,dite_eq_left small,dite_eq_left hi,dite_eq_left ok,amount]
        exact congrArg (inspect s + ·) (sum_same _ fun i =>
          congrArg (link s + ·) (ih _ _ (t i) _ (ok i)))

theorem rank_pos (jobs : List Job) : 0 < ranks (jobs.map Job.batch) := by
  induction jobs with
  | nil => exact Nat.zero_lt_one
  | cons j l ih => exact Nat.mul_pos (PackedHistory.bin_pos j.batch.fit) ih

def ceiling (s k l : ℕ) := k * (inspect s + link s) * l

theorem amount_le (s k : ℕ) (rs : List Stamp) (ws : List (List Stamp)) (jobs : List Job) :
    amount s k rs ws jobs ≤ ceiling s k (ranks (jobs.map Job.batch)) := by
  induction k generalizing rs ws jobs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have i := Nat.le_mul_of_pos_right (inspect s) (rank_pos jobs)
    unfold ceiling
    rw [Nat.succ_mul,add_mul,Nat.add_mul (inspect s)]
    cases rs with
    | nil =>
      cases ws with
      | nil => rw [amount]; omega
      | cons l ls =>
        have b := ih l ls jobs
        unfold ceiling at b
        rw [amount]; omega
    | cons e es =>
      cases jobs with
      | nil => exact Nat.zero_le _
      | cons j jobs =>
        have eq : ranks ((j::jobs).map Job.batch) = j.batch.M*ranks (jobs.map Job.batch) := rfl
        rw [eq] at i ⊢
        have u := Nat.mul_le_mul_left j.batch.M (ih es ws jobs)
        have v := Nat.mul_le_mul_left j.batch.M (Nat.le_mul_of_pos_right (link s) (rank_pos jobs))
        unfold ceiling at u
        rw [← mul_assoc,mul_comm j.batch.M (k * _),mul_assoc] at u
        conv at v => rhs; rw [← mul_assoc,mul_comm j.batch.M (link s),mul_assoc]
        rw [amount,Nat.mul_add]
        omega

end ThinMatmul.LiveCap.Inventory.Meter
