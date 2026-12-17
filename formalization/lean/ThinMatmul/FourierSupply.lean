import ThinMatmul.FourierProduct

/-!
# A common algebra for several padded transform orders

Choose any sublist of the primes with any smaller exponents.
The same algebra supplies all of these Fourier transforms, their
inverses, and independent evaluation on the reserved copies.
-/

namespace ThinMatmul.Fourier
open Lean.Grind ThinMatmul.Panel ThinMatmul.SpareCopies
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {l : List Order} {h : Nat}

structure Part (l : List Order) where
  q : Order
  chosen : q ∈ l
  b : Nat
  le : b ≤ q.a

def Part.size (p : Part l) := p.q.p ^ p.b

def Distinct (s : List (Part l)) := s.Pairwise (fun i j => i.q.p ≠ j.q.p)

theorem coprime (i j : Part l) (ne : i.q.p ≠ j.q.p) :
    Nat.Coprime i.size j.size := by
  apply Nat.Coprime.pow
  apply (i.q.prime.2 _ (Nat.gcd_dvd_left i.q.p j.q.p)).resolve_right
  intro eq
  have e : i.q.p ∣ j.q.p := eq ▸ Nat.gcd_dvd_right i.q.p j.q.p
  exact ne ((j.q.prime.2 i.q.p e).resolve_left (Nat.ne_of_gt i.q.prime.1))

theorem coprime_rest (i : Part l) (s : List (Part l))
    (ne : ∀ j ∈ s, i.q.p ≠ j.q.p) :
    Nat.Coprime i.size (s.map Part.size).prod := by
  induction s with
  | nil => exact Nat.coprime_one_right _
  | cons j s ih =>
    exact (coprime i j (ne j (by simp))).mul_right
      (ih fun k h => ne k (List.mem_cons_of_mem _ h))

theorem divides (s : List (Part l)) (ok : Distinct s) :
    (s.map Part.size).prod ∣ common l := by
  induction s with
  | nil => exact Nat.one_dvd _
  | cons i s ih =>
    exact (coprime_rest i s (List.pairwise_cons.mp ok).1).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow _ i.le) (order_dvd i.q i.chosen))
      (ih (List.pairwise_cons.mp ok).2)

namespace Algebra
variable (A : Algebra K l) (c : K) (hc : c * (common l : K) = 1)

def prepare (s : List (Part l)) : List (Digit A.E) :=
  s.map fun i => A.digit c hc i.q i.chosen i.b i.le

theorem order_eq (s : List (Part l)) : modulus (A.prepare c hc s) = (s.map Part.size).prod := by
  induction s with
  | nil => rfl
  | cons i s ih => exact congrArg (i.size * ·) ih

theorem prepare_ok (s : List (Part l)) (ok : Distinct s) :
    compatible (A.prepare c hc s) := by
  induction s with
  | nil => exact True.intro
  | cons i s ih =>
    have ne := coprime_rest i s (List.pairwise_cons.mp ok).1
    rw [← A.order_eq c hc] at ne
    exact ⟨ne,ih (List.pairwise_cons.mp ok).2⟩

def transform (s : List (Part l)) (ok : Distinct s) :
    Iso A.E (Fin (modulus (A.prepare c hc s))) := by
  have d : modulus (A.prepare c hc s) ∣ common l := by
    rw [A.order_eq]
    exact divides s ok
  exact iso (product_principal _ (A.prepare_ok c hc s ok)) _
    (unit_divisor d _ (A.D.embed_unit hc))

theorem run (s : List (Part l)) (ok : Distinct s)
    (v : Vec A.E (cells h (factors (A.prepare c hc s)))) :
    let d := A.prepare c hc s
    let t := factors d
    let y := layers h 1 t (axes (padding h) t v)
    (∀ j i, readCopy (h+1) t (widen h (digits t) j) y (encode d i) =
      (A.transform c hc s ok).f (readCopy h t j v ∘ encode d) i) ∧
    (∀ j, spare h (digits t) j → readCopy (h+1) t j y = (fun _ => 0)) :=
  copies _ (A.prepare_ok c hc s ok) v

end Algebra
end ThinMatmul.Fourier
