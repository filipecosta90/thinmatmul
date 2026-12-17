import ThinMatmul.GradedExpansionWindow
import ThinMatmul.FiniteCutsStorage

/-!
# Path and term exponents in the four-label construction

There is one factor per step. The exponent per expansion is at most
C(k) r n⁸, with C(k) explicit. Whenever r² ≤ c n, the u-th power of
the expansion size fits in 2^(n⁹) once n ≥ c (u C(k))².
-/

namespace ThinMatmul.FiniteCuts
open Lean.Grind Std ThinMatmul.GradedExpansion
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A]
  [IsLinearOrder A] [OrderedRing A]
variable {n P k c r steps u : Nat} {S : Type}

def constant (k : Nat) := 1 + (2*k+2)*(2*k+1)

theorem capacity (p : Plan K S 1 P) (ws : List (Window p A))
    (layers : ws.length ≤ k*n*r) (cut : ∀ w ∈ ws, w.width ≤ (n:A)^6) :
    p.capacity ws + ((1:Nat):A) ≤ ((2*(k*n*r*n^6)+1:Nat):A) := by
  have byLength : (ws.map Window.width).sum ≤ ((ws.length * n^6:Nat):A) := by
    clear layers
    induction ws with
    | nil => simp [Semiring.natCast_zero, Std.le_refl]
    | cons w l ih =>
      have first := cut w List.mem_cons_self
      have tail := ih fun a ha => cut a (List.mem_cons_of_mem _ ha)
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Semiring.natCast_add,
        Semiring.natCast_pow]
      grind
  have up := OrderedRing.natCast_le_natCast_of_le (R := A) _ _ (Nat.mul_le_mul_right (n^6) layers)
  rw [Plan.capacity, Semiring.natCast_add,
    Semiring.natCast_mul 2 _, ← Semiring.ofNat_eq_natCast 2]
  grind

theorem exponent (hn : 0 < n) (hr : 0 < r) (k : Nat) :
    1 + (2*k*n+2)*(2*(k*n*r*n^6)+1) ≤ constant k * r * n^8 := by
  have big : 1 ≤ n*r*n^6 := Nat.mul_pos (Nat.mul_pos hn hr) (Nat.pow_pos hn)
  have bigger : 1 ≤ r*n^8 := Nat.mul_pos hr (Nat.pow_pos hn)
  have a : 2*k*n + 2 ≤ (2*k+2)*n := by grind
  have b : 2*(k*n*r*n^6)+1 ≤ (2*k+1)*(n*r*n^6) := by grind
  apply Nat.le_trans (Nat.add_le_add bigger (Nat.mul_le_mul a b))
  unfold constant
  exact Nat.le_of_eq (by grind)

theorem base_size (hp : P ≤ 2^(k*n)) (hs : steps ≤ 2^(k*n)) :
    2*(steps*P)+1 ≤ 2^(2*k*n+2) := by
  have small := Nat.mul_le_mul hs hp
  rw [← Nat.pow_add] at small
  rw [show 2*k*n+2 = (k*n+k*n)+2 by grind, Nat.pow_add _ _ 2]
  have pos : 0 < 2^(k*n+k*n) := Nat.pow_pos (by decide)
  omega

/-- One output expansion under the parameters of the four-label construction, with
the number of arithmetic steps and predecessor choices each bounded
by 2^(k n). -/
theorem paths [CommRing K] (p : Plan K S 1 P) (ws : List (Window p A))
    (tracks : p.Tracks ws) (hn : 0 < n) (hr : 0 < r)
    (layers : ws.length ≤ k*n*r) (cut : ∀ w ∈ ws, w.width ≤ (n:A)^6)
    (hp : P ≤ 2^(k*n)) (hs : steps ≤ 2^(k*n)) (s : S) :
    (p.expand steps s).length ≤ 2^(constant k * r * n^8) := by
  have length := (p.sparse_expansion ws tracks (capacity p ws layers cut)
    (n := steps) (x := 2*(steps*P)+1) (by omega) (by omega) s).1
  apply Nat.le_trans length
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (base_size hp hs) _))
  rw [← Nat.pow_mul, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (exponent hn hr k)

/-- For any desired fraction 1/u of the main exponent, the explicit
threshold follows by squaring u C r ≤ n. -/
theorem sublinear {C : Nat} (root : r^2 ≤ c*n) (large : c*(u*C)^2 ≤ n) :
    C*r*n^8*u ≤ n^9 := by
  have aux : u*C*r ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [Nat.mul_pow]
    apply Nat.le_trans (Nat.mul_le_mul_left _ root)
    rw [Nat.mul_left_comm, ← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ large) (Nat.le_of_eq (by grind))
  calc
    _ = (u*C*r)*n^8 := by grind
    _ ≤ n*n^8 := Nat.mul_le_mul_right _ aux
    _ = _ := by grind

theorem paths_power [CommRing K] (p : Plan K S 1 P) (ws : List (Window p A))
    (tracks : p.Tracks ws) (hn : 0 < n) (hr : 0 < r)
    (layers : ws.length ≤ k*n*r) (cut : ∀ w ∈ ws, w.width ≤ (n:A)^6)
    (hp : P ≤ 2^(k*n)) (hs : steps ≤ 2^(k*n))
    (root : r^2 ≤ c*n) (large : c*(u*constant k)^2 ≤ n) (s : S) :
    (p.expand steps s).length^u ≤ 2^(n^9) := by
  have f := Nat.pow_le_pow_left (paths p ws tracks hn hr layers cut hp hs s) u
  rw [← Nat.pow_mul] at f
  exact Nat.le_trans f (Nat.pow_le_pow_right (by decide) (sublinear root large))

/-- A relative term budget for a list of output slots. The initial
and projection costs can be charged separately from the expansion. -/
theorem term_count [CommRing K] (p : Plan K S 1 P) (ws : List (Window p A))
    (tracks : p.Tracks ws) (hn : 0 < n) (hr : 0 < r)
    (layers : ws.length ≤ k*n*r) (cut : ∀ w ∈ ws, w.width ≤ (n:A)^6)
    (hp : P ≤ 2^(k*n)) (hs : steps ≤ 2^(k*n))
    (root : r^2 ≤ c*n) (large : c*(u*constant k)^2 ≤ n)
    (outputs : List S) (degree : Nat) :
    (degree^2 * (outputs.flatMap (p.expand steps)).length)^u ≤
      (degree^2 * outputs.length)^u * 2^(n^9) := by
  have length : (outputs.flatMap (p.expand steps)).length ≤
      outputs.length * 2^(constant k*r*n^8) := by
    induction outputs with
    | nil => simp
    | cons s l ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add ih (paths p ws tracks hn hr layers cut hp hs s)
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ length) _)
  rw [← Nat.mul_assoc, Nat.mul_pow, ← Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (sublinear root large))

end ThinMatmul.FiniteCuts
