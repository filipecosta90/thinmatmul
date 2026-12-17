import FlexAPI

/-! Root lengths first double the accumulated size, then take half of
the remaining budget. The recursion uses only integer arithmetic. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.Border.Grow
variable {d s w : ℕ}

def plan (d s w : ℕ) : List ℕ :=
  if _h : 2≤d ∧ d≤w then
    Flex.n d s w :: plan d (s+Flex.n d s w) (w-Flex.n d s w)
  else []
termination_by w
decreasing_by unfold Flex.n;omega

@[simp] theorem plan.nil (h : w<d) : plan d s w = [] := by
  rw [plan,dite_eq_right (by omega)]

@[simp] theorem plan.cons (hd : 2≤d) (h : d≤w) :
    plan d s w = Flex.n d s w :: plan d (s+Flex.n d s w) (w-Flex.n d s w) := by
  rw [plan,dite_eq_left ⟨hd,h⟩]

private theorem log_mono {a b : ℕ} (ha : 0<a) (h : a≤b) : a.log2 ≤ b.log2 := by
  by_contra! e
  have q := Nat.pow_le_pow_right (by decide : 0<2) (show b.log2+1≤a.log2 by omega)
  exact (Nat.lt_log2_self (n:=b)).not_ge (q.trans ((Nat.log2_self_le (by omega : a≠0)).trans h))

private theorem double {a b : ℕ} (ha : 0<a) (h : 2*a≤b) : a.log2+1 ≤ b.log2 := by
  by_contra! e
  have q := Nat.pow_le_pow_right (by decide : 0<2) (show b.log2+1≤a.log2+1 by omega)
  have r : 2^(a.log2+1) ≤ b := by
    rw [pow_succ]
    have := Nat.log2_self_le (by omega : a≠0)
    omega
  exact (Nat.lt_log2_self (n:=b)).not_ge (q.trans r)

theorem capacity (d s w : ℕ) (hd : 12 ≤ d) :
    (plan d s w).length+(d+s).log2 ≤ (d+s+w).log2+(w-1).log2 ∧
    (plan d s w).sum ≤ w ∧ w ≤ (plan d s w).sum+d := by
  by_cases e : d≤w
  · have le : Flex.n d s w ≤ w/2 := min_le_right ..
    have l : 1 ≤ Flex.n d s w := by unfold Flex.n;omega
    obtain ⟨a,b,c⟩ := capacity d (s+Flex.n d s w) (w-Flex.n d s w) hd
    rw [show d+(s+Flex.n d s w)+(w-Flex.n d s w)=d+s+w by omega] at a
    rw [plan.cons (by omega) e,List.length_cons,List.sum_cons]
    refine ⟨?_,by omega,by omega⟩
    have up := log_mono (show 0<d+s by omega) (show d+s≤d+(s+Flex.n d s w) by omega)
    have down := log_mono (show 0<w-Flex.n d s w-1 by omega)
      (show w-Flex.n d s w-1≤w-1 by omega)
    by_cases grow : d+s ≤ w/2
    · have := double (show 0<d+s by omega)
        (show 2*(d+s)≤d+(s+Flex.n d s w) by unfold Flex.n;omega)
      omega
    · have := double (show 0<w-Flex.n d s w-1 by omega)
        (show 2*(w-Flex.n d s w-1)≤w-1 by unfold Flex.n;omega)
      omega
  · rw [plan.nil (by omega),List.length_nil,List.sum_nil]
    have := log_mono (show 0<d+s by omega) (show d+s≤d+s+w by omega)
    omega
termination_by w
decreasing_by unfold Flex.n;omega

theorem large_root (d s w : ℕ) (hd : 12 ≤ d) (hw : d≤w) (fit : d+s≤2*w) :
    ∃ n ∈ plan d s w, d+s+w ≤ 9*n := by
  rw [plan.cons (by omega) hw]
  by_cases grow : d+s ≤ w/2
  · have eq : Flex.n d s w=d+s := min_eq_left grow
    obtain ⟨n,mem,size⟩ := large_root d (s+Flex.n d s w) (w-Flex.n d s w) hd
      (by omega) (by omega)
    exact ⟨n,List.mem_cons_of_mem _ mem,by omega⟩
  · exact ⟨_,List.mem_cons_self,by unfold Flex.n; omega⟩
termination_by w
decreasing_by unfold Flex.n;omega

end ThinMatmul.Border.Grow
