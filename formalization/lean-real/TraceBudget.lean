import TraceTotal

/-! Convert the explicit total to a single degree. This step takes
the maximum over the fixed table before the input area is known. -/
namespace ThinMatmul.Cascade.Compile

def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ N, f N ≤ (N+2)^k

namespace Poly
variable {f g : ℕ → ℕ} {X : Type _}

theorem constant (a : ℕ) : Poly (fun _ => a) :=
  ⟨a,fun N => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

theorem linear : Poly (fun n => n) := ⟨1,fun N => by simp⟩

theorem mul (h : Poly f) (e : Poly g) : Poly (fun N => f N * g N) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,e⟩ := e
  exact ⟨a+b,fun N => (Nat.mul_le_mul (h N) (e N)).trans_eq (pow_add ..).symm⟩

theorem add (h : Poly f) (e : Poly g) : Poly (fun N => f N + g N) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,e⟩ := e
  refine ⟨a+b+1,fun N => ?_⟩
  have l := (h N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have r := (e N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]
  exact (Nat.add_le_add l r).trans (by rw [← mul_two];exact Nat.mul_le_mul_left _ (by omega))

theorem power (h : Poly f) (r : ℕ) : Poly (fun N => f N ^ r) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a*r,fun N => (Nat.pow_le_pow_left (h N) _).trans_eq (pow_mul ..).symm⟩

theorem sum (xs : List X) (f : X → ℕ → ℕ) (h : ∀ x, Poly (f x)) :
    Poly (fun N => (xs.map fun x => f x N).sum) := by
  induction xs with
  | nil => exact constant 0
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h x).add ih

end Poly

open Poly
variable {n C L : ℕ}

theorem Station.poly (p : Station n C L) {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun N => p.cap (f N)) :=
  ((constant _).mul ((h.power _).add ((constant _).mul (h.power _)))).add
    ((constant _).mul (h.power _))

theorem Machine.polynomial (M : Machine) (D : ℕ) : Poly (M.recordBound D) := by
  have e := (constant 8).mul linear
  have w : Poly (fun N => envelope D (8*N) 3) :=
    (((constant _).mul ((e.power _).power _)).power _).mul ((constant _).mul (e.mul e))
  unfold recordBound
  refine Poly.sum M.table.stations
    (fun p N => (8*N+1)^15 * (Triple.cost p (8*N) + envelope D (8*N) 3)) ?_
  intro p
  exact ((e.add (constant 1)).power 15).mul
    ((((p.1.poly e).add (p.2.1.poly e)).add (p.2.2.poly e)).add w)

theorem Machine.charged (M : Machine) :
    ∃ k : ℕ, ∀ a b, 0 < a → 0 < b → M.recordCost a b ≤ (a*b+2)^k := by
  obtain ⟨D,h⟩ := M.record_bound
  obtain ⟨k,f⟩ := M.polynomial D
  exact ⟨k,fun a b x y => (h a b x y).trans (f _)⟩

end ThinMatmul.Cascade.Compile
