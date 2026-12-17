import CurveGrant

/-! Each split borrows just its own monomial digits. On return it may
lose two rounding bits plus one digit for each exchange. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open ThinMatmul.Dyadic (Pair level)
open Population (ell r)
open PackedBranch (Dots Job events returned)
open PackedHistory (Batch)
noncomputable section
variable {n s : ℕ} {i : Fin 3} {j : Job} {jobs : List Job} {V : Dots}
  {u : List Pair} {T : Table s n}

def sane (n s : ℕ) (j : Job) := j.p+1 ≤ 2*r n ∧ j.batch.s ≤ s

def singles (jobs : List Job) := jobs.map fun j => [j]

theorem single_eq (jobs : List Job) :
    PackedBranch.batches (singles jobs) = jobs.map Job.batch := by
  induction jobs with
  | nil => rfl
  | cons j l ih => exact congrArg (List.cons j.batch) ih

theorem line_eq (T : Table s n) {bands : List ℕ} (h : jobs.map receipt = T.line (Table.part n bands)) :
    jobs.map Job.batch = T.group bands := by
  rw [← T.batches,← h,List.map_map]; rfl

theorem bounds (e : jobs.map receipt = T.line u) (mem : ∀ q ∈ u, q ∈ pairs n) :
    ∀ j ∈ jobs, sane n s j := by
  intro j hj
  have m := List.mem_map_of_mem (f:=receipt) hj
  rw [e] at m
  obtain ⟨q,hq,k⟩ := List.mem_flatMap.mp m
  obtain ⟨b,hb,eq⟩ := List.mem_map.mp k
  have v := (Dyadic.ordered (level n) n).2 q (mem q (List.mem_reverse.mp hq))
  have hi : Dyadic.visits n (level n) ≤ r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  obtain ⟨f,g⟩ := Prod.mk.inj eq
  have p := (Prod.mk.inj g).1
  refine ⟨?_,?_⟩
  · change _ = j.p+1 at p
    omega
  · change b = j.batch at f
    rw [← f]
    exact (T.bound (q:=q) hb).1

def row (j : Job) (i : Fin 3) := events [j] i

theorem row_eq (j : Job) (i : Fin 3) :
    PackedPool.input (row j i) = j.before i ∧ PackedPool.output (row j i) = j.after i := by
  simpa [row,events] using (j.events_spec i).2.2

def scratch (n : ℕ) (j : Job) (i : Fin 3) :=
  2 + 2*ell n*(if j.batch.held = i then j.batch.k else 0)

theorem need_cons (n s : ℕ) (i : Fin 3) (j : Job) (jobs : List Job) :
    need n s i ((j::jobs).map Job.batch) = scratch n j i + need n s i (jobs.map Job.batch) := by
  simp only [need,scratch,List.map_cons,List.length_cons,exchange,List.sum_cons]
  ring

theorem size_bound (a : sane n s j) : j.p+1 ≤ 2^(2*ell n) := by
  apply a.1.trans
  unfold r
  rw [← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  have := (Population.level_ell n).1
  have := Population.ell_pos n
  omega

theorem entry (a : sane n s j) (i : Fin 3) :
    n^50*PackedPool.input (row j i) ≤ 2^(50*ell n + 2*ell n*s) := by
  rw [(row_eq j i).1,pow_add]
  apply Nat.mul_le_mul
  · rw [Nat.mul_comm 50,pow_mul]
    exact Nat.pow_le_pow_left (Population.ell_lower _) _
  unfold Job.before PackedBranch.place
  split
  · rw [pow_mul]
    exact (Nat.pow_le_pow_left (size_bound a) _).trans
      (Nat.pow_le_pow_right (by positivity) a.2)
  · exact Nat.two_pow_pos _

theorem loss (a : sane n s j) (i : Fin 3) :
    4*PackedPool.input (row j i) ≤ 2^scratch n j i * PackedPool.output (row j i) := by
  rw [(row_eq j i).1,(row_eq j i).2,scratch,pow_add,show (2:ℕ)^2 = 4 by decide,mul_assoc 4]
  apply Nat.mul_le_mul_left
  by_cases h : i = j.batch.held
  · subst i
    simp only [Job.before,Job.after,PackedBranch.place,ite_true,Job.entry,Job.exit]
    rw [pow_mul]
    refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left (size_bound a) j.batch.k)
      (Nat.pow_le_pow_left (Nat.le_succ (j.p+1)) _))
    rw [←pow_add,Nat.add_sub_of_le j.batch.fit]
  · simp [Job.before,Job.after,PackedBranch.place,h,Ne.symm h,PackedBranch.units]

def Ready (n : ℕ) : List Job → Dots → Prop
  | [],_ => True
  | j::jobs,V => (∀ i, n^50*PackedPool.input (row j i) < V i) ∧
    Ready n jobs (returned [j] (n^50) V)

theorem ready (hn : 257 ≤ n) (h : ∀ j ∈ jobs, sane n s j)
    (cap : ∀ i, 2^need n s i (jobs.map Job.batch) ≤ V i) : Ready n jobs V := by
  have high : 3 ≤ n^50 := (show 3 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
  induction jobs generalizing V with
  | nil => trivial
  | cons j jobs ih =>
    have a := h _ List.mem_cons_self
    have room (i : Fin 3) : n^50*PackedPool.input (row j i) < V i := by
      apply lt_of_le_of_lt (entry a i)
      refine lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) ?_) (cap i)
      unfold need
      omega
    refine ⟨room,ih (fun _ w => h _ (List.mem_cons_of_mem _ w)) ?_⟩
    intro i
    let m := PackedPool.output (row j i)
    let v := returned [j] (n^50) V i
    obtain ⟨f,g⟩ := PackedPool.positive (PackedBranch.events_spec [j] i).1
    have e : V i * m ≤ 4 * (PackedPool.input (row j i) * v) :=
      PackedPool.two_bits high f g (room _)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^scratch n j i*m from Nat.mul_pos (Nat.two_pow_pos _) g)
    calc
      _ = 2^need n s i ((j::jobs).map Job.batch) * m := by rw [need_cons,pow_add]; ac_rfl
      _ ≤ V i * m := Nat.mul_le_mul_right _ (cap _)
      _ ≤ _ := (e.trans_eq (mul_assoc _ _ _).symm).trans
        ((Nat.mul_le_mul_right v (loss a i)).trans_eq (mul_comm _ _))

end
end ThinMatmul.Aspect.Splits
