import GlobalBorderShape
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
universe u
open Real Aspect Filter
variable {K : Type u} [Field K] {a b c x y D : ℝ}

variable {T s n k x : ℕ} {l : List ℕ}

/-- Groups fill all n intervals. Each group is affordable from the preceding
time, and each has size at most one plus n/T. -/
structure Groups (T s n : ℕ) (l : List ℕ) : Prop where
  cost : l.sum = n
  pos : ∀ j ∈ l, 0 < j
  cap : ∀ j ∈ l, T*j ≤ T+n
  local_cap : ∀ p t j, l = p++j::t → T*j ≤ T+(s+p.sum)

private theorem break_up (k n m : ℕ) (ok : n ≤ k*m) :
    ∃ l : List ℕ, l.sum=n ∧ l.length ≤ k ∧ ∀ j ∈ l, 0 < j ∧ j ≤ m := by
  induction k generalizing n with
  | zero => simp at ok; exact ⟨[],by simp [ok]⟩
  | succ k ih =>
    by_cases empty : n=0
    · exact ⟨[],by simp [empty]⟩
    rw [Nat.succ_mul] at ok
    obtain ⟨l,a,b,c⟩ := ih (n-min n m) (by omega)
    refine ⟨min n m::l,?_,?_,?_⟩
    · simp only [List.sum_cons,a];omega
    · simp only [List.length_cons];omega
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · by_cases g : m=0
        · simp [g] at ok;omega
        omega
      · exact c _ h

private theorem short_groups (T s n : ℕ) (ht : 0<T) (ok : n ≤ s+1) :
    ∃ l : List ℕ, Groups T s n l ∧ l.length ≤ T := by
  have a : n ≤ T*((n-1)/T+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have e := Nat.mod_add_div (n-1) T
    have f := Nat.mod_lt (n-1) ht
    omega
  obtain ⟨l,e,b,d⟩ := break_up T n _ a
  have f (j) (hj : j∈l) : T*j ≤ T+(n-1) := by
    have v := Nat.mul_le_mul_left T (d j hj).2
    rw [Nat.mul_add,Nat.mul_one] at v
    have e := Nat.mod_add_div (n-1) T
    omega
  exact ⟨l,⟨e,fun j hj => (d j hj).1,fun j hj => by have := f _ hj;omega,fun p t j eq => by
    have := f j (by simp [eq]);omega⟩,b⟩

private theorem together {m : ℕ} {r : List ℕ} (a : Groups T s n l)
    (b : Groups T (s+n) m r) : Groups T s (n+m) (l++r) := by
  refine ⟨by rw [List.sum_append,a.cost,b.cost],?_,?_,?_⟩
  · intro j hj;exact (List.mem_append.mp hj).elim (a.pos j) (b.pos j)
  · intro j hj
    exact (List.mem_append.mp hj).elim (fun h => by have := a.cap j h;omega)
      (fun h => by have := b.cap j h;omega)
  · intro p t j eq
    rcases List.append_eq_append_iff.mp eq with ⟨u,e,f⟩|⟨u,e,f⟩
    · have lo := b.local_cap u t j f
      rw [e,List.sum_append,a.cost];omega
    · cases u with
      | nil =>
        simp at e f
        have lo := b.local_cap [] t j f.symm
        simp at lo
        have := a.cost
        rw [e] at this
        omega
      | cons y u =>
        simp only [List.cons_append,List.cons.injEq] at f
        rw [f.1]
        exact a.local_cap p u y e

theorem groups (T s n k : ℕ) (ht : 0<T)
    (ok : n+s+1 ≤ 2^k*(s+1)) :
    ∃ l : List ℕ, Groups T s n l ∧ l.length ≤ T*k := by
  induction k generalizing n s with
  | zero =>
    simp at ok
    have : n=0 := by omega
    subst n
    exact ⟨[],⟨rfl,by simp,by simp,by simp⟩,by simp⟩
  | succ k ih =>
    rcases le_total n (s+1) with cut|cut
    · obtain ⟨l,g,c⟩ := short_groups T s n ht cut
      exact ⟨l,g,c.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    obtain ⟨l,a,b⟩ := short_groups T s (s+1) ht le_rfl
    have o : n-(s+1)+(s+(s+1))+1 ≤ 2^k*(s+(s+1)+1) := by
      rw [show s+(s+1)+1=2*(s+1) by omega,←Nat.mul_assoc,←pow_succ]
      omega
    obtain ⟨r,c,d⟩ := ih _ _ o
    refine ⟨l++r,?_,?_⟩
    · simpa only [Nat.add_sub_of_le cut] using together a c
    rw [List.length_append,Nat.mul_succ];omega

theorem Groups.short (h : Groups T s n l) : l.length ≤ n := by
  rw [← h.cost]
  have g := h.pos
  clear h
  induction l with
  | nil => simp
  | cons j l ih =>
    have f := g j List.mem_cons_self
    have o := ih (fun b e => g b (List.mem_cons_of_mem _ e))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem Groups.le (h : Groups T s n l) {j} (hj : j∈l) : j ≤ n :=
  (List.single_le_sum (fun _ _ => Nat.zero_le _) j hj).trans h.cost.le

end ThinMatmul.Border.Global
