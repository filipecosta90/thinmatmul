import WindowSelectTicket

/-! All powers and partial products in the tests for a selected block
are controlled before division. In particular, a small quotient alone
would not bound the size of the funding numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 48000
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Layout inputs outputs Pooled Pools returned)
open Adaptive (cfg)
open SingleRun (ranks)
variable {m n d s H N : ℕ} {jobs : List Job} {F G : Shapes s} {j : Job}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

theorem one_exit (l : Layout s j) (i : Fin 3) :
    j.after i ≤ 2^s*j.before i := by
  have e : j.exit ≤ 2^s * j.entry := by
    calc
      _ ≤ (j.p+2)^j.batch.s := Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)
      _ ≤ (2*(j.p+1))^j.batch.s := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (batch_bound l))
  by_cases hit : i = j.batch.held
  · simpa only [Job.after,Job.before,PackedBranch.place,hit,ite_true] using e
  · simp only [Job.after,Job.before,PackedBranch.place,hit,ite_false,PackedBranch.units,
      mul_one];exact Nat.two_pow_pos _

theorem growth (q : Plan s jobs F G) (st : ClockPlan.Stable q) (i : Fin 3) :
    PackedBranch.outputs jobs i ≤ 2^(s*jobs.length)*PackedBranch.inputs jobs i := by
  induction q with
  | done => simp [PackedBranch.inputs,PackedBranch.outputs]
  | sort => contradiction
  | @fork j l G a branch ih =>
    let h : PackedHistory.Rank j.batch := ⟨0,PackedHistory.bin_pos j.batch.fit⟩
    have p := Nat.mul_le_mul (one_exit a i) (ih h (st h))
    rw [List.length_cons,Nat.mul_succ,pow_add,mul_comm (2^(_*_))]
    exact p.trans_eq (mul_mul_mul_comm ..)

private theorem increasing (f : Job → ℕ) (h : ∀ j, 0 < f j)
    {l r : List Job} (sub : l.Sublist r) : (l.map f).prod ≤ (r.map f).prod := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans (Nat.le_mul_of_pos_left _ (h a))
  | cons_cons a _ ih => exact Nat.mul_le_mul_left _ ih

theorem monotone {l r : List Job} (sub : l.Sublist r) (i : Fin 3) :
    PackedBranch.inputs l i ≤ PackedBranch.inputs r i ∧ PackedBranch.outputs l i ≤ PackedBranch.outputs r i := by
  have a (j : Job) : 0 < j.before i := by
    unfold Job.before PackedBranch.place PackedBranch.units Job.entry
    split <;> positivity
  have b (j : Job) : 0 < j.after i := by
    unfold Job.after PackedBranch.place PackedBranch.units Job.exit
    split <;> positivity
  exact ⟨increasing (fun j => j.before i) a sub,increasing (fun j => j.after i) b sub⟩

theorem inventory (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) (i : Fin 3) :
    u.space ≤ V i ∧ V i ≤ N^16896 ∧ entries s jobs (V i) ≤ N^18944 ∧
    PackedBranch.inputs jobs i ≤ u.space ∧ PackedBranch.outputs jobs i ≤ N^18944 ∧
    target jobs (n^50) V i ≤ N^18944 := by
  have growth₀ := growth q mark.stable i
  have large := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (u.large i).2
  have pos : 0 < u.space := volume_pos u.hn _ _ _
  have fits := Nat.le_of_dvd pos (u.spaces i).1
  have v : V i ≤ N^16896 := by
    refine (u.incoming_bound i).trans (le_trans ?_ (Nat.pow_le_pow_left room _))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := u.scale_bound;omega)
  have e : entries s jobs (V i) ≤ N^18944 := by
    refine (Nat.mul_le_mul_left _ (u.incoming_bound i)).trans
      (le_trans ?_ (Nat.pow_le_pow_left room _))
    rw [← pow_add,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have := u.product mark
      have := u.scale_bound
      omega)
  refine ⟨large,v,e,fits,growth₀.trans ((Nat.mul_le_mul_left _ (fits.trans large)).trans e),?_⟩
  rw [target_eq]
  refine (u.spaces i).2.trans ((Nat.mul_le_mul_left _ growth₀).trans ?_)
  have base : u.base i * PackedBranch.inputs jobs i = u.kept i := congrFun u.kept_eq i
  rw [mul_left_comm,base]
  exact (Nat.mul_le_mul_left _ (u.fits i)).trans e

theorem products (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) (i : Fin 3) (l : List Job) (sub : l.Sublist jobs) :
    PackedBranch.inputs l i ≤ N^16896 ∧ PackedBranch.outputs l i ≤ N^18944 ∧
    (n^50-1)*(V i * PackedBranch.outputs l i) ≤ N^35890 ∧ n^50 * PackedBranch.inputs l i ≤ N^16946 := by
  obtain ⟨a,b,_,h₁,h₂,_⟩ := inventory u mark room i
  have h := Nat.pow_le_pow_left (actual_sizes u mark room).1 50
  have before := (monotone sub i).1.trans (h₁.trans (a.trans b))
  have after := (monotone sub i).2.trans h₂
  exact ⟨before,after,
    (Nat.mul_le_mul ((Nat.sub_le ..).trans h) (Nat.mul_le_mul b after)).trans_eq
      (by rw [← pow_add,← pow_add]),
    (Nat.mul_le_mul h before).trans_eq (pow_add _ 50 16896).symm⟩

end ThinMatmul.LiveCap.Inventory.Meter
