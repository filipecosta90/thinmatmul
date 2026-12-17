import ThinMatmul.WindowResetChain

/-!
# Validity on the initial coordinates

Window execution goes backwards. If the validity tests of the
windows still to come only look at outside coordinates, one check
on the initial support suffices. No new masks are needed.
-/
namespace ThinMatmul.ReaderPolicy.WindowData
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowPower WindowShear SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r : Nat} {S : Type}
    {g : S → A}
abbrev Windows (K : Type u) [CommRing K] (N r : Nat) (g : S → A) := List (WindowData K N r g)

def valid (W : WindowData K N r g) (i : S) : Prop :=
  ∀ x z, W.part.put x z = i → ∃ w, (W.setup x).Valid (coordLabels (roots (W.readers x)) z) w

def allowed (ws : Windows K N r g) (i : S) := ∀ W ∈ ws, W.valid i

def independent : Windows K N r g → Prop
  | [] => True
  | W::ws => (∀ x i j, allowed ws (W.part.put x i) → allowed ws (W.part.put x j)) ∧ independent ws

theorem zeros (ws : Windows K N r g) :
    Reset.original (ws.map reset) (fun _ => 0) = (fun _ => 0) := by
  induction ws with
  | nil => rfl
  | cons W ws ih =>
    rw [List.map_cons,Reset.original,Function.comp_apply]
    have eq : W.reset.action (fun _ => 0) = (fun _ => 0) := by
      funext z
      refine W.part.all_slots (Q := fun i => W.reset.action (fun _ => 0) i = 0) ?_ z
      intro x i
      exact congrFun ((W.restrict (fun _ => 0) x).trans
        ((W.setup x).control.product_linear _).zero) i
    rw [eq,ih]

theorem legal_of_initial (ws : Windows K N r g) (h : independent ws) (v : Vec K S)
    (support : ∀ i, v i ≠ 0 → allowed ws i) : legal ws v := by
  induction ws generalizing v with
  | nil => trivial
  | cons W ws ih =>
    have ok : W.accepts v :=
      fun x z hz => support _ hz W List.mem_cons_self x z rfl
    refine ⟨ok,ih h.2 _ ?_⟩
    rw [← W.supported v ok]
    refine W.part.all_slots ?_
    intro x j nonzero
    by_cases hit : ∃ i, v (W.part.put x i) ≠ 0
    · obtain ⟨i,hi⟩ := hit
      exact h.1 x i j fun U hu => support _ hi U (List.mem_cons_of_mem W hu)
    have blank : v ∘ W.part.put x = (fun _ => 0) :=
      funext fun i => Classical.byContradiction fun ne => hit ⟨i,ne⟩
    have eq := W.restrict v x
    rw [blank,((W.setup x).control.product_linear _).zero] at eq
    exact False.elim (nonzero (congrFun eq j))

end ThinMatmul.ReaderPolicy.WindowData
