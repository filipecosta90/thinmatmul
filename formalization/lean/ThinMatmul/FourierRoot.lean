import ThinMatmul.PanelTiles

/-!
# Prime-power roots in a commutative ring

The relation on the top root implies all the required orthogonality
identities, even with zero divisors. For a unit residue k modulo p,
the geometric sums of lengths p and k both annihilate the sum at the
kth power of the root. Euclidean subtraction reduces those two lengths
to 1. This avoids any cancellation in the ring.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {p a b k : Nat}

def Prime (p : Nat) := 1 < p ∧ ∀ n, n ∣ p → n = 1 ∨ n = p

def geom (x : K) (n : Nat) := total (List.range n) (fun j => x ^ j)

theorem pow_mul (x : K) (m n : Nat) : x ^ (m*n) = (x ^ m) ^ n := by
  induction n with
  | zero => simp [Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ,Semiring.pow_add,ih,Semiring.pow_succ]

theorem geom_add (x : K) (m n : Nat) :
    geom x (m+n) = geom x m + x ^ m * geom x n := by
  unfold geom
  rw [List.range_add,total_append,total_map,
    through_total _ _ (fun y => x ^ m * y) (Semiring.left_distrib _)]
  simp only [Semiring.pow_add]

@[simp] theorem geom_zero (x : K) : geom x 0 = 0 := rfl

@[simp] theorem geom_one (x : K) : geom x 1 = 1 := by
  change x ^ 0 + 0 = _
  rw [Semiring.pow_zero,AddCommMonoid.add_zero]

theorem geom_mul (x : K) (m n : Nat) :
    geom x (m*n) = geom x m * geom (x ^ m) n := by
  induction n with
  | zero => simp [Semiring.mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ,geom_add,ih,geom_add (x ^ m),geom_one,pow_mul]
    grind

theorem geom_at_one (n : Nat) : geom (1 : K) n = (n : K) := by
  induction n with
  | zero => simp [Semiring.natCast_zero]
  | succ n ih =>
    rw [geom_add,ih,geom_one,Semiring.natCast_add,Semiring.natCast_one,Semiring.one_pow]
    grind

theorem telescope (x : K) (n : Nat) : (x-1)*geom x n = x ^ n - 1 := by
  induction n with
  | zero => rw [geom_zero,Semiring.pow_zero]; grind
  | succ n ih =>
    rw [geom_add,geom_one,Semiring.pow_succ,Semiring.left_distrib,ih]
    grind

theorem annihilate_sub (x z : K) {m n : Nat} (le : m ≤ n)
    (hm : geom x m * z = 0) (hn : geom x n * z = 0) : geom x (n-m) * z = 0 := by
  have e := geom_add x (n-m) m
  rw [Nat.sub_add_cancel le] at e
  rw [e,Semiring.right_distrib,Semiring.mul_assoc,hm,Semiring.mul_zero,
    AddCommMonoid.add_zero] at hn
  exact hn

theorem annihilate_gcd (x z : K) (m n : Nat) (hm : geom x m * z = 0)
    (hn : geom x n * z = 0) : geom x (Nat.gcd m n) * z = 0 := by
  by_cases m0 : m = 0
  · rw [m0,Nat.gcd_zero_left]; exact hn
  by_cases n0 : n = 0
  · rw [n0,Nat.gcd_zero_right]; exact hm
  by_cases le : m ≤ n
  · rw [← Nat.gcd_sub_self_right le]
    exact annihilate_gcd x z m (n-m) hm (annihilate_sub x z le hm hn)
  · have le' : n ≤ m := by omega
    rw [← Nat.gcd_sub_self_left le']
    exact annihilate_gcd x z (m-n) n (annihilate_sub x z le' hn hm) hn
termination_by m+n
decreasing_by all_goals omega

theorem prime_sum (hp : Prime p) (x : K) (hx : geom x p = 0) (hk : ¬ p ∣ k) :
    geom (x ^ k) p = 0 := by
  have co : Nat.gcd p k = 1 := by
    apply (hp.2 _ (Nat.gcd_dvd_left p k)).resolve_right
    intro h
    exact hk (h ▸ Nat.gcd_dvd_right p k)
  have e : geom x k * geom (x ^ k) p = 0 := by
    rw [← geom_mul,Nat.mul_comm,geom_mul,hx,Semiring.zero_mul]
  have h := annihilate_gcd x (geom (x ^ k) p) p k
    (by rw [hx,Semiring.zero_mul]) e
  rwa [co,geom_one,Semiring.one_mul] at h

theorem pow_swap (x : K) (m n : Nat) : (x ^ m) ^ n = (x ^ n) ^ m := by
  rw [← pow_mul,Nat.mul_comm,pow_mul]

theorem power_sum (hp : Prime p) (b : Nat) (x : K)
    (hx : geom (x ^ (p^b)) p = 0) (k : Nat) (hk : ¬ p^(b+1) ∣ k) :
    geom (x ^ k) (p^(b+1)) = 0 := by
  induction b generalizing x k with
  | zero =>
    rw [Nat.pow_one] at hk ⊢
    rw [Nat.pow_zero,Semiring.pow_one] at hx
    exact prime_sum hp x hx hk
  | succ b ih =>
    rw [Nat.pow_succ,geom_mul]
    by_cases h : p ∣ k
    · obtain ⟨v,rfl⟩ := h
      have hh : geom ((x ^ p) ^ (p^b)) p = 0 := by
        rw [← pow_mul,Nat.mul_comm,← Nat.pow_succ]
        exact hx
      have hv : ¬ p^(b+1) ∣ v := by
        intro e
        exact hk (by rw [Nat.pow_succ,Nat.mul_comm]; exact Nat.mul_dvd_mul_left p e)
      rw [pow_mul x p v,ih _ hh _ hv,Semiring.zero_mul]
    · rw [pow_swap x k,prime_sum hp _ hx h,Semiring.mul_zero]

/-- Relation imposed separately for each maximal prime power. -/
structure Root (p a : Nat) (z : K) : Prop where
  prime : Prime p
  pos : 0 < a
  equation : geom (z ^ (p^a/p)) p = 0

namespace Root
variable {z : K} (h : Root p a z)
include h

theorem order : z ^ (p^a) = 1 := by
  have e := telescope (z ^ (p^a/p)) p
  have d : p ∣ p^a := by
    simpa using Nat.pow_dvd_pow p h.pos
  rw [h.equation,Semiring.mul_zero,← pow_mul,Nat.div_mul_cancel d] at e
  grind

theorem lower_order (le : b ≤ a) : (z ^ (p^a/p^b)) ^ (p^b) = 1 := by
  rw [← pow_mul,Nat.div_mul_cancel (Nat.pow_dvd_pow p le),h.order]

theorem lower_equation (le : b+1 ≤ a) :
    geom ((z ^ (p^a/p^(b+1))) ^ (p^b)) p = 0 := by
  have hp : 0 < p := Nat.lt_trans (by decide) h.prime.1
  have e : p^a/p * p = (p^a/p^(b+1) * p^b) * p := by
    rw [Nat.mul_assoc,← Nat.pow_succ,Nat.div_mul_cancel (Nat.pow_dvd_pow p le)]
    exact Nat.div_mul_cancel (by simpa using Nat.pow_dvd_pow p h.pos)
  rw [← pow_mul,← Nat.eq_of_mul_eq_mul_right hp e]
  exact h.equation

theorem orthogonal (le : b ≤ a) (k : Nat) :
    geom ((z ^ (p^a/p^b)) ^ k) (p^b) = if p^b ∣ k then ((p^b : Nat) : K) else 0 := by
  by_cases dk : p^b ∣ k
  · rw [ite_eq_left dk]
    obtain ⟨m,rfl⟩ := dk
    rw [pow_mul _ (p^b) m,h.lower_order le,Semiring.one_pow,geom_at_one]
  · rw [ite_eq_right dk]
    cases b with
    | zero => simp at dk
    | succ b => exact power_sum h.prime b _ (h.lower_equation le) k dk

end Root
end ThinMatmul.Fourier
