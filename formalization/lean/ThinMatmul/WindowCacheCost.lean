import ThinMatmul.WindowCache

/-!
# Arithmetic charged to every cache test

Using the full layer depth in every prefix bound gives one common
linear-size allowance per scan. The sum counts repeated endpoints,
all input arrays, both signs and the one-factor direct evaluation.
-/
namespace ThinMatmul.WindowPower.Table
open Lean.Grind Std Layer WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {S : Type} [DecidableEq S] {K : Type u} [CommRing K] {P t : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}
    (fs : List (Step K S P)) (s : Schedule S) (nd : s.entries.Nodup) (n : Nat)
    (c : Code K γ R t) (B : Nat)

def charge (b : Band S A) (j : Nat) :=
  Cutoff.cost (b.z n) γ (Sparse.network s nd (fs.take j)) c B

def cost (bs : List (Band S A)) :=
  (bs.map fun b => (b.times.map (charge fs s nd n c B b)).sum).sum

def allowance (P j m t B : Nat) := 2*100*16*2305*B*m^t*Sparse.work P j

omit [CommRing K] in
theorem prefix_bound (j : Nat) :
    (Sparse.network s nd (fs.take j)).cost ≤ s.size * Sparse.work P fs.length := by
  apply Nat.le_trans (Sparse.cost _ _ _)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (show (fs.take j).length ≤ fs.length by rw [List.length_take]; omega)) _)

theorem test_cost (E : Exponential A) (pos : 0 < γ) (hγ : γ ≤ R)
    (ht : 0 < t) (few : 1 < t → (s.size:A) * E.e (-γ) * 2 ≤ (s.size:A))
    (many : t ≤ B) (b : Band S A)
    (moment : ∀ sign, mass (Cutoff.signed (b.z n) sign) E s.entries ≤ (s.size:A)*E.e γ)
    (j : Nat) :
    (charge fs s nd n c B b j:A) * γ ≤ (allowance P fs.length s.size t B:A)*R :=
  Cutoff.cost_bound (b.z n) γ E (Sparse.network s nd (fs.take j)) c
    pos hγ ht moment few (by unfold Sparse.work; omega) (prefix_bound fs s nd j) many

omit [DecidableLE A] [LawfulOrderLT A] in
theorem sum_cost {I : Type} (f : I → Nat) (l : List I) (a : Nat)
    (h : ∀ i ∈ l, (f i:A) * γ ≤ (a:A)*R) :
    ((l.map f).sum:A)*γ ≤ ((l.length*a:Nat):A)*R := by
  induction l with
  | nil => simp [Semiring.zero_mul,Semiring.natCast_zero,Std.le_refl]
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Semiring.natCast_add,
      Semiring.natCast_add,Semiring.right_distrib,Semiring.right_distrib,AddCommMonoid.add_comm]
    exact OrderedAdd.add_le_add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
      (h _ List.mem_cons_self)

theorem cost_bound (E : Exponential A) (pos : 0 < γ) (hγ : γ ≤ R)
    (ht : 0 < t) (few : 1 < t → (s.size:A) * E.e (-γ) * 2 ≤ (s.size:A))
    (many : t ≤ B) (bs : List (Band S A)) (moment : Moments bs s γ n E) :
    (cost fs s nd n c B bs:A)*γ ≤
      ((visits bs * allowance P fs.length s.size t B:Nat):A)*R := by
  induction bs with
  | nil => simp [cost,visits,Semiring.zero_mul,Semiring.natCast_zero,Std.le_refl]
  | cons b bs ih =>
    have head := sum_cost (charge fs s nd n c B b) b.times _
      (fun j _ => test_cost fs s nd n c B E pos hγ ht few many b
        (moment b List.mem_cons_self) j)
    rw [Band.times_length] at head
    have tail := ih (fun a ha => moment a (List.mem_cons_of_mem _ ha))
    unfold cost visits at *
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,
      Semiring.natCast_add,Semiring.natCast_add,Semiring.right_distrib,Semiring.right_distrib]
    exact OrderedAdd.add_le_add head tail

end ThinMatmul.WindowPower.Table
