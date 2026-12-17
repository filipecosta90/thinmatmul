import TraceBudget

/-! The rectangular candidate list can be generated without computing
a large power merely to reject it. Count the bits in the records even
when using unary fields, with a terminator on each field. -/
namespace ThinMatmul.Cascade.Compile
namespace Enumerate
variable {d m N : ℕ}

def allowed (m q : ℕ) := decide (m ≠ 0 ∧ q ≤ m.log2)

theorem allowed_eq (m q : ℕ) : allowed m q = decide (2^q ≤ m) := by
  by_cases h : m = 0
  · subst m
    simp [allowed]
  simp [allowed,h,Nat.le_log2 h]

def stage (m : ℕ) : List Entry :=
  let l := List.range (m+1)
  cross (l.filter (allowed m)) (cross l (cross l (cross l l Prod.mk) Prod.mk) Prod.mk) Prod.mk

def generate : ℕ → ℕ → List (List Entry)
  | 0,_ => [[]]
  | d+1,m => cross (stage (2*m)) (generate d (2*m)) List.cons

theorem generated (d m : ℕ) : generate d m = trials d m := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih =>
    have h : stage (2*m) = choices (2*m) := by
      have e : allowed (2*m) = fun q => decide (2^q ≤ 2*m) := funext (allowed_eq _)
      simp only [stage,choices,e]
    rw [generate,trials,ih,h]

def bits : Entry → ℕ
  | (q,u,v,h,w) => (q+1)+(u+1)+(v+1)+(h+1)+(w+1)

theorem row {xs : List Entry} (hit : xs ∈ trials d m) (le : 2^d*m ≤ N) :
    (xs.map bits).sum ≤ d*(5*(N+1)) := by
  induction d generalizing xs m with
  | zero =>
    simp only [trials,List.mem_singleton] at hit
    simp [hit]
  | succ d ih =>
    obtain ⟨q,u,v,h,w,rest,rfl,a,b,c,f,g,k,z⟩ := unroll hit le
    have small : q < N := Nat.lt_two_pow_self.trans_le a
    rw [List.map_cons,List.sum_cons,Nat.succ_mul,add_comm (d*_)]
    exact Nat.add_le_add (by simp only [bits];omega) (ih k z)

def footprint (d m : ℕ) :=
  ((generate d m).map fun xs => (xs.map bits).sum).sum

theorem size (d m : ℕ) : footprint d m ≤ (2^d*m+1)^(5*d) * (d*(5*(2^d*m+1))) := by
  unfold footprint
  rw [generated]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (trials_size d m))
  exact sum_bounded _ _ fun _ hit => row hit le_rfl

theorem polynomial (d : ℕ) : Poly (footprint d) := by
  have h := ((Poly.constant (2^d)).mul Poly.linear).add (Poly.constant 1)
  obtain ⟨k,p⟩ := (h.power (5*d)).mul ((Poly.constant d).mul ((Poly.constant 5).mul h))
  exact ⟨k,fun N => (size d N).trans (p N)⟩

end Enumerate
end ThinMatmul.Cascade.Compile
