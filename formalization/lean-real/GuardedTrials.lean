import CatalogTriples
import TraceTrials

/-! Restrict the power at each station before any seed is loaded.
The local area budget doubles at each descent. The test uses the
integer logarithm of that budget, so even a failed test is small. -/
set_option autoImplicit false
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ m N a b q u v h w : ℕ} {ns : List ℕ} {xs : List Entry}

def cheap (n m q : ℕ) : Bool := decide (0 < m ∧ n*q ≤ m.log2)

theorem cheap_iff : cheap n m q = true ↔ 2^(n*q) ≤ m := by
  simp only [cheap,decide_eq_true_eq]
  by_cases z : m = 0
  · subst m
    have := Nat.two_pow_pos (n*q)
    omega
  have eq := Nat.log2_lt (k:=n*q) z
  omega

def choices (n m : ℕ) := (Compile.choices m).filter fun e => cheap n m e.1

def trials : List ℕ → ℕ → List (List Entry)
  | [],_ => [[]]
  | n::ns,m => cross (choices n (2*m)) (trials ns (2*m)) List.cons

theorem subset (hit : xs ∈ trials ns m) : xs ∈ Compile.trials ns.length m := by
  induction ns generalizing xs m with
  | nil => exact hit
  | cons n ns ih =>
    rw [trials] at hit
    obtain ⟨x,hx,tail,ht,rfl⟩ := cross_inv hit
    rw [List.length_cons,Compile.trials]
    exact mem_cross List.cons (List.mem_filter.mp hx).1 (ih ht)

theorem trials_bound (ns : List ℕ) (m : ℕ) :
    (trials ns m).length ≤ (2^ns.length*m+1)^(5*ns.length) := by
  induction ns generalizing m with
  | nil => simp [trials]
  | cons n ns ih =>
    rw [trials,length_cross,List.length_cons,Nat.mul_succ,pow_add,mul_comm _ (_^5)]
    have eq : 2^ns.length*(2*m) = 2^(ns.length+1)*m := by ring
    have amp : 2*m ≤ 2^(ns.length+1)*m := by
      rw [← eq]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    refine Nat.mul_le_mul ?_ ?_
    · exact (List.length_filter_le _ _).trans ((choices_size _).trans
        (Nat.pow_le_pow_left (Nat.add_le_add_right amp 1) _))
    · rw [← eq]; exact ih _

theorem trials_three (n n₁ n₂ a b : ℕ) :
    (trials [n,n₁,n₂] (a*b)).length ≤ (8*(a*b)+1)^15 :=
  trials_bound _ _

theorem unroll (hit : xs ∈ trials (n::ns) m) (large : 2^(ns.length+1)*m ≤ N) :
    ∃ q u v h w rest, xs = (q,u,v,h,w)::rest ∧
      2^(n*q) ≤ N ∧ u ≤ N ∧ v ≤ N ∧ h ≤ N ∧ w ≤ N ∧
      rest ∈ trials ns (2*m) ∧ 2^ns.length*(2*m) ≤ N := by
  rw [trials] at hit
  obtain ⟨⟨q,u,v,h,w⟩,e,x,hx,rfl⟩ := cross_inv hit
  have amp : 2^ns.length*(2*m) ≤ N := by rw [← mul_assoc,← pow_succ]; exact large
  have more : 2*m ≤ N := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans amp
  obtain ⟨mem,ok⟩ := List.mem_filter.mp e
  obtain ⟨_,b,c,i,j⟩ := entry mem
  exact ⟨q,u,v,h,w,x,rfl,(cheap_iff.mp ok).trans more,b.trans more,c.trans more,
    i.trans more,j.trans more,hx,amp⟩

theorem fits_entry {ρ x : ℝ} (hn : 0 < n) (high : (q:ℝ) ≤ x/n)
    (hm : rows ρ x * cols ρ x ≤ m) (mem : (q,u,v,h,w) ∈ Compile.choices (2*m)) :
    (q,u,v,h,w) ∈ choices n (2*m) := by
  refine List.mem_filter.mpr ⟨mem,cheap_iff.mpr ?_⟩
  have hq := (le_div_iff₀ (show 0 < (n:ℝ) by positivity)).mp high
  have cx : ((n*q:ℕ):ℝ) ≤ 2*x := by
    rw [Nat.cast_mul,mul_comm]
    linarith [show (0:ℝ) ≤ q*(n:ℝ) by positivity]
  have z : ((2:ℝ)^(n*q)) ≤ ((m:ℕ):ℝ) := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) cx).trans
      ((vol_le ρ x).trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hm))
  exact (show 2^(n*q) ≤ m by exact_mod_cast z).trans (Nat.le_mul_of_pos_left m (by decide))

end ThinMatmul.Cascade.Compile.Guarded
