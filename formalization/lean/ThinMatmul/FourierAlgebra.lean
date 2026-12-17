import ThinMatmul.FourierExtension

/-!
# Simultaneous roots for all prime-power factors

A tower of monic quotients supplies one algebra for any finite list
of maximal prime powers Q. Its rank is the product of the Q-Q/p, at
most the product of the Q. Every lower transform uses a power of the
same corresponding root. Only the common order needs a specified
inverse, and only in the base ring.
-/

namespace ThinMatmul
open Lean.Grind ThinMatmul.Panel ThinMatmul.Copies
attribute [local instance] Semiring.natCast
universe u
variable {K L : Type u} [CommRing K] [CommRing L]

namespace Copies.Coordinates
variable {e : Nat} (D : Coordinates K L e)

theorem embed_one : D.embed 1 = 1 := by
  apply D.ext
  intro i
  rw [D.coord_embed,Semiring.mul_one]

theorem embed_zero : D.embed 0 = 0 := by
  have h := D.embed_add 0 0
  rw [Semiring.add_zero] at h
  grind

theorem embed_nat (n : Nat) : D.embed (n : K) = (n : L) := by
  induction n with
  | zero => rw [Semiring.natCast_zero,Semiring.natCast_zero,D.embed_zero]
  | succ n ih => rw [Semiring.natCast_succ,Semiring.natCast_succ,D.embed_add,ih,D.embed_one]

theorem embed_pow (x : K) (n : Nat) : D.embed (x ^ n) = (D.embed x) ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero,Semiring.pow_zero,D.embed_one]
  | succ n ih => rw [Semiring.pow_succ,Semiring.pow_succ,D.mul,ih]

theorem embed_geom (x : K) (n : Nat) :
    D.embed (Fourier.geom x n) = Fourier.geom (D.embed x) n := by
  unfold Fourier.geom
  rw [through_total _ _ D.embed D.embed_add]
  simp only [D.embed_pow]

theorem embed_root {p a : Nat} {z : K} (r : Fourier.Root p a z) :
    Fourier.Root p a (D.embed z) :=
  ⟨r.prime,r.pos,by rw [← D.embed_pow,← D.embed_geom,r.equation,D.embed_zero]⟩

theorem embed_unit {n : Nat} {c : K} (hc : c * (n : K) = 1) :
    D.embed c * (n : L) = 1 := by
  rw [← D.embed_nat,← D.mul,hc,D.embed_one]

end Copies.Coordinates

namespace Fourier
variable {l : List Order}

def rank (l : List Order) := (l.map Order.degree).prod
def common (l : List Order) := (l.map Order.size).prod

theorem rank_le (l : List Order) : rank l ≤ common l := by
  induction l with
  | nil => exact Nat.le_refl 1
  | cons q l ih => exact Nat.mul_le_mul q.degree_le ih

theorem order_dvd (q : Order) (h : q ∈ l) : q.p ^ q.a ∣ common l := by
  induction l with
  | nil => simp at h
  | cons r l ih =>
    rcases List.mem_cons.mp h with eq|h
    · subst r; exact Nat.dvd_mul_right q.size (common l)
    · exact Nat.dvd_mul_left_of_dvd (ih h) r.size

structure Algebra (K : Type u) [CommRing K] (l : List Order) where
  E : Type u
  [ring : CommRing E]
  D : Coordinates K E (rank l)
  z : ∀ q : Order, q ∈ l → E
  roots : ∀ q (h : q ∈ l), Root q.p q.a (z q h)

attribute [instance] Algebra.ring

namespace Algebra
variable (A : Algebra K l)

def base (K : Type u) [CommRing K] : Algebra K [] where
  E := K
  D := Coordinates.trivial K
  z _ h := False.elim (List.not_mem_nil h)
  roots _ h := False.elim (List.not_mem_nil h)

def adjoin (q : Order) : Algebra K (q::l) := by
  let r := q.relation A.E
  let z := fun (s : Order) (h : s ∈ q::l) =>
    if e : s = q then r.X
    else r.coordinates.embed (A.z s ((List.mem_cons.mp h).resolve_left e))
  refine ⟨r.E,A.D.chain r.coordinates,z,?_⟩
  intro s h
  unfold z
  split
  · rename_i e
    subst s
    exact q.root
  · exact r.coordinates.embed_root (A.roots s _)

def make (K : Type u) [CommRing K] : (l : List Order) → Algebra K l
  | [] => base K
  | q :: l => (make K l).adjoin q

def digit (c : K) (unit : c * (common l : K) = 1)
    (q : Order) (h : q ∈ l) (b : Nat) (le : b ≤ q.a) : Digit A.E :=
  (A.roots q h).digit le (order_dvd q h) _ (A.D.embed_unit unit)

end Algebra
end Fourier
end ThinMatmul
