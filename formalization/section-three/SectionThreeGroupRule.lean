import GlobalBorderGroups

/-! Round up the prescribed group size, shortening
only the last group. The greedy schedule is no longer than any
schedule obeying the smaller local cap from the doubling argument. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ThinMatmul.Border.Grow.Half

/-- Integral ceiling of the fraction of a group earned so far. -/
def ceilRatio (s T : ℕ) := (s+T-1)/T

theorem ceilRatio_eq (s : ℕ) {T : ℕ} (ht : 0<T) :
    ceilRatio s T = ⌈(s:ℝ)/T⌉₊ := by
  have tp : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  unfold ceilRatio
  apply Nat.le_antisymm
  · have low := (div_le_iff₀ tp).mp (Nat.le_ceil ((s:ℝ)/T))
    have bound : s ≤ ⌈(s:ℝ)/T⌉₊*T := by exact_mod_cast low
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul ht,Nat.succ_mul]
    omega
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀ tp).mpr
    have pay : s ≤ (s+T-1)/T*T := by
      rw [Nat.mul_comm]
      have := Nat.mod_add_div (s+T-1) T
      have := Nat.mod_lt (s+T-1) ht
      omega
    exact_mod_cast pay

/-- Here T is the constant D times the mesh logarithm L. -/
def groupLength (L T s n : ℕ) := L + ceilRatio (min s n) T

/-- On the first root the elapsed interval count s is below n. -/
def firstGroups (L T s m : ℕ) : List ℕ :=
  if _h : 0 < L ∧ 0 < m then
    let j := min m (groupLength L T s (s+m))
    j :: firstGroups L T (s+j) (m-j)
  else []
termination_by m
decreasing_by
  have h : 0 < groupLength L T s (s+m) := Nat.add_pos_left (by omega) _
  omega

variable {L T s m n : ℕ} {l : List ℕ}

theorem first_cost (hl : 0<L) (ht : 0<T) (s m : ℕ) :
    (firstGroups L T s m).sum = m ∧
      ∀ p t j, firstGroups L T s m = p++j::t → T*j ≤ T*(L+1)+(s+p.sum) := by
  by_cases h : 0<m
  · let j := min m (L+ceilRatio s T)
    have jp : 0<j := lt_min h (Nat.add_pos_left hl _)
    have jl : j≤m := min_le_left ..
    have room : T*j ≤ T*(L+1)+s := by
      have a := Nat.mul_le_mul_left T (show j ≤ L+ceilRatio s T from min_le_right ..)
      rw [Nat.mul_add] at a
      have := Nat.mul_div_le (s+T-1) T
      unfold ceilRatio at a
      rw [Nat.mul_add T L 1,Nat.mul_one]
      omega
    obtain ⟨mass,step⟩ := first_cost hl ht (s+j) (m-j)
    rw [firstGroups,dite_eq_left ⟨hl,h⟩]
    simp only [groupLength,min_eq_left (Nat.le_add_right s m)]
    change (j::firstGroups L T (s+j) (m-j)).sum = m ∧ _
    refine ⟨by rw [List.sum_cons,mass];omega,?_⟩
    intro p t i eq
    cases p with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      rw [←eq.1]
      simpa using room
    | cons b p =>
      rw [List.cons_append,List.cons.injEq] at eq
      have cap := step p t i eq.2
      rw [List.sum_cons,←eq.1]
      omega
  · have eq : m = 0 := by omega
    simp [eq,firstGroups]
termination_by m
decreasing_by omega

theorem first_count (hl : 0<L) (ht : 0<T)
    (cap : ∀ p t j, l = p++j::t → T*j ≤ T+(n+p.sum))
    (least : n≤s) (bill : s+m≤n+l.sum) :
    (firstGroups L T s m).length ≤ l.length := by
  induction l generalizing s m n with
  | nil =>
    rw [List.sum_nil] at bill
    have : m=0 := by omega
    simp [this,firstGroups]
  | cons a l ih =>
    by_cases h : 0<m
    case neg => simp [firstGroups,h]
    let j := min m (L+ceilRatio s T)
    have paid : a≤L+ceilRatio s T := by
      have e := cap [] l a rfl
      simp only [List.sum_nil,Nat.add_zero] at e
      have b : a-1 ≤ s/T := (Nat.le_div_iff_mul_le ht).mpr (by
        rw [Nat.sub_mul,Nat.one_mul,Nat.mul_comm];omega)
      have f : s/T ≤ ceilRatio s T := Nat.div_le_div_right (by omega)
      omega
    rw [firstGroups,dite_eq_left ⟨hl,h⟩]
    simp only [groupLength,min_eq_left (Nat.le_add_right s m),List.length_cons]
    change (firstGroups L T (s+j) (m-j)).length+1 ≤ _
    by_cases finish : m≤L+ceilRatio s T
    · have e : m-j=0 := by unfold j;omega
      simp [e,firstGroups]
    rw [List.sum_cons] at bill
    refine Nat.succ_le_succ (ih (n:=n+a) ?_ (by unfold j;omega) (by unfold j;omega))
    intro p t i eq
    have e := cap (a::p) t i (by rw [List.cons_append,eq])
    rw [List.sum_cons] at e
    omega

theorem first_length (hl : 0<L) (ht : 0<T) (size : n+0+1 ≤ 2^L*(0+1)) :
    (firstGroups L T 0 n).length ≤ T*L := by
  obtain ⟨l,groups,len⟩ := Global.groups T 0 n L ht size
  exact (first_count hl ht groups.local_cap le_rfl (by rw [groups.cost])).trans len

end ThinMatmul.Border.Grow.Half
