import ThinMatmul.WindowPowerEval
import ThinMatmul.BlockVariancePadding

/-!
# Overlapping grade intervals

Each interval has its own grade and indicates the steps it charges.
Uncharged steps preserve that grade, even on nondefault edges. A
covered step is charged by at least one active interval. We lift
these conditions to all tensor factors before applying either cutoff.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedExpansion ThinMatmul.WeightedScan
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}
    {A : Type v} [CommRing A]

structure Band (S : Type) (A : Type v) where
  lo : Nat
  hi : Nat
  τ : Nat
  positive : 0 < τ
  grade : S → A
  charge : Nat → Bool

namespace Band
variable (b : Band S A)

def Active (j : Nat) := b.lo ≤ j ∧ j+1 ≤ b.hi

def Law (b : Band S A) (l : List (Step K S P)) : Prop :=
  ∀ j f, l[j]? = some f → b.Active j → ∀ s,
    b.grade (f s).main.1 = b.grade s ∧
    ∀ a ∈ (f s).extra, b.grade a.1 = b.grade s + (if b.charge j then 1 else 0)

def count (j : Nat) (e : Move P) := if b.charge j then changes e else 0

omit [CommRing K] [CommRing A] in
theorem count_cons (j : Nat) (a : Option (Fin P)) (e : Move P) :
    b.count j (a::e) = b.count j [a] + b.count j e := by
  simp [count,changes,List.countP_cons]
  split <;> omega

variable {l : List (Step K S P)}

theorem first (h : b.Law l) (j : Nat) (hj : b.Active j) (s : S) (e : Move P)
    (he : e ∈ (base l).edges j s) :
    b.grade ((base l).prev j s e) = b.grade s + (b.count j e : A) := by
  obtain ⟨f,hf,alt⟩ := Layer.source _ _ j s e he
  have r := h j f hf hj s
  rcases alt with ⟨z,eq⟩ | ⟨o,k,hk⟩
  · change b.grade ((compile _ _).prev _ _ _) = _
    rw [eq,r.1]
    simp [count,z,Semiring.natCast_zero,Semiring.add_zero]
  · have a := r.2 (_,k) hk
    unfold count
    rw [o]
    split <;> simp_all only [base,ite_true,Bool.false_eq_true,ite_false,Semiring.natCast_one,
      Semiring.natCast_zero]

theorem tensor_rise (h : b.Law l) (j : Nat) (hj : b.Active j) (t : Nat)
    (s : Tuple S t) (e : Move P) (he : e ∈ choices (base l) j t s) :
    value b.grade (entries t (previous (base l) j t s e)) =
      value b.grade (entries t s) + (b.count j e : A) := by
  induction t generalizing e with
  | zero =>
    have e0 : e = [] := List.mem_singleton.mp he
    subst e
    simp [entries,count,changes,value,Semiring.natCast_zero,Semiring.add_zero]
  | succ t ih =>
    rw [next] at he
    obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨e,hrest,rfl⟩ := List.mem_map.mp hm
    have r := b.first h j hj s.1 [a] (by
      rw [single_edges]
      exact List.mem_map.mpr ⟨a,ha,rfl⟩)
    have tail := ih s.2 e hrest
    change b.grade ((base l).prev j s.1 [a]) +
        value b.grade (entries t (previous (base l) j t s.2 e)) =
      b.grade s.1 + value b.grade (entries t s.2) + (b.count j (a::e) : A)
    rw [r,tail,b.count_cons j a e,Semiring.natCast_add]
    grind

end Band

def Covered (l : List (Step K S P)) (bs : List (Band S A)) : Prop :=
  (∀ b ∈ bs, b.Law l) ∧
  ∀ j, j < l.length → ∃ b ∈ bs, b.Active j ∧ b.charge j = true

end ThinMatmul.WindowPower
