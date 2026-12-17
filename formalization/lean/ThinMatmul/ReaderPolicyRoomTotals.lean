import ThinMatmul.ReaderPolicyRoomLoss

/-!
# The window loss for the policy itself

There are at most 4N² reserved positions on each root. At each one
the local count of discarded sites is controlled relative to the
size at entry. No assumption on the activity masks is needed.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

theorem total_loss_bound (hn : 4 ≤ N) {t : Nat} (ht : t ≤ 4*N^2) :
    16*N^3*t ≤ N^10 := by
  apply Nat.le_trans (Nat.mul_le_mul_left _ ht)
  have hs : 16*N^3*(4*N^2) = 64*N^5 := by
    rw [Nat.mul_mul_mul_comm,← Nat.pow_add]
  rw [hs]
  have h : 64 ≤ N^5 := Nat.le_trans (by decide : 64 ≤ 4^5) (Nat.pow_le_pow_left hn 5)
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.le_of_eq (Nat.pow_add N 5 5).symm)

namespace Setup
variable (s : Setup l) (i : Cursor a l) (q : Word l)

theorem least_prefix (t : Nat) (le : t ≤ a.m) :
    least (a.shape (i.label q)) ≤ least (s.current i q t) + 16*N^3*t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h := ih (by omega)
    let k : Fin a.m := ⟨t,le⟩
    change _ ≤ least (s.current i q (k.val+1)) + _
    rw [s.advance,Nat.mul_succ]
    cases e : s.pick i k q with
    | none =>
      change _ ≤ least (s.current i q t) + _
      omega
    | some c =>
      have r := child_least c (i.label q k).fst
      rw [s.test_base i k q _ c e] at r
      have u := Nat.le_trans r (Nat.add_le_add_left (lost_le c) _)
      apply Nat.le_trans h
      apply Nat.le_trans (Nat.add_le_add_right u _)
      exact Nat.le_of_eq (Nat.add_right_comm _ _ _ |>.trans (Nat.add_assoc _ _ _))

theorem least_bound (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (t : Nat) (le : t ≤ a.m) (ht : t ≤ 4*N^2) :
    N^91 ≤ least (s.current i q t) := by
  have hl := s.least_prefix i q t le
  have bound := total_loss_bound hn ht
  have h : N^10 ≤ N^91 := Nat.pow_le_pow_right (by omega) (by decide)
  have hi := Nat.mul_le_mul_right (N^91) hn
  rw [← Nat.pow_succ'] at hi
  change 4*N^91 ≤ N^92 at hi
  omega

private theorem sum_cost {n a b c z t : Nat} (base : b ≤ a) (sub : c ≤ b)
    (prior : n*(a-b) ≤ z*t*a) (step : n*(b-c) ≤ z*b) :
    n*(a-c) ≤ z*(t+1)*a := by
  have s := Nat.le_trans step (Nat.mul_le_mul_left z base)
  rw [show a-c = (a-b)+(b-c) by omega,Nat.mul_add,Nat.mul_succ,Nat.add_mul]
  exact Nat.add_le_add prior s

theorem cost_prefix (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (t : Nat) (le : t ≤ a.m) (ht : t ≤ 4*N^2) :
    let A := (a.shape (i.label q)).schedule.size
    let B := (s.current i q t).schedule.size
    B ≤ A ∧ N^91*(A-B) ≤ 16*N^3*t*A := by
  induction t with
  | zero =>
    rw [current]
    simp
  | succ t ih =>
    have prev := ih (by omega) (by omega)
    let k : Fin a.m := ⟨t,le⟩
    change (s.current i q (k.val+1)).schedule.size ≤ _ ∧
      _ * (_ - (s.current i q (k.val+1)).schedule.size) ≤ _
    rw [s.advance]
    cases e : s.pick i k q with
    | none =>
      refine ⟨prev.1,Nat.le_trans prev.2 (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩
    | some c =>
      have base := s.test_base i k q _ c e
      have low := s.least_bound i q hn initial k.val (by show t ≤ _; omega) (by show t ≤ _; omega)
      rw [← base] at low
      have g := lost_relative c (i.label q k).fst low
      rw [base] at g
      exact ⟨Nat.le_trans g.1 prev.1,
        sum_cost prev.1 g.1 prev.2 (Nat.le_trans g.2 (Nat.mul_le_mul_right _ (lost_le c)))⟩

theorem cost_window (hn : 4 ≤ N) (initial : N^92 ≤ least (a.shape (i.label q)))
    (ht : a.m ≤ 4*N^2) :
    let A := (a.shape (i.label q)).schedule.size
    let B := (s.current i q a.m).schedule.size
    N^91 ≤ least (s.current i q a.m) ∧ B ≤ A ∧ N^91*(A-B) ≤ N^10*A := by
  have h := s.cost_prefix i q hn initial a.m (Nat.le_refl _) ht
  exact ⟨s.least_bound i q hn initial _ (Nat.le_refl _) ht,h.1,
    Nat.le_trans h.2 (Nat.mul_le_mul_right _ (total_loss_bound hn ht))⟩

end Setup

namespace DyadicBlock.Dual

theorem window_slots (b b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ps : List (Shape N))
    (i : Cursor a (make K b (bandList b₀ r) (by omega) hr ps)) :
    a.m ≤ 4*N^2 := by
  have bands : (bandList b₀ r).length = r := by simp [bandList]
  have len := make_ticks K b (bandList b₀ r) (by omega) hr ps i
  have h := ticks_short b (bandList b₀ r)
  have small : r ≤ N := by
    have := Nat.log2_le_self (N-1)
    unfold Population.ell at short
    omega
  rw [bands] at h
  have bound := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr) small
  rw [Nat.mul_assoc 4 N N,← Nat.pow_two] at bound
  exact len ▸ Nat.le_trans h bound

end DyadicBlock.Dual
end ThinMatmul.ReaderPolicy
