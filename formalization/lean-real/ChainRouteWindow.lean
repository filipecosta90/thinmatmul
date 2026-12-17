import ChainRoutePath

/-! Evaluation of one whole window. Use the labels of the actual
input or the canonical word of the valid history. -/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowShear SpareCopies
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N r : Nat} {S : Type}
    {g : S → A} {a : Reader K N} {l : List (Reader K N)}

theorem Setup.edge_eq (s : Setup l) (q : Word l) (i : Cursor a l) (k : Fin a.m)
    (x y : Local a) :
    s.edge q i k x y = ((s.rounds i k q).split K).map (Layer.delta x) y := by
  have eq : @Layer.delta K _ (Local a) a.eq x = Layer.delta x := by
    rw [Subsingleton.elim a.eq (inferInstanceAs (DecidableEq (Local a)))]
  exact congrArg (fun v => ((s.rounds i k q).split K).map v y) eq

namespace WindowData
variable (W : WindowData K N r g) [DecidableEq S] (t : W.X)

theorem read_entry (q : Word (W.readers t)) (x y : Space (W.readers t))
    (w : PackedHistory.History (W.setup t).batches)
    (valid : (W.setup t).Valid q w)
    (input : (W.setup t).Valid (coordLabels (roots (W.readers t)) x) w) :
    W.reset.action (Layer.delta (W.part.put t x)) (W.part.put t y) =
      (W.setup t).across q x y := by
  classical
  have pull : Layer.delta (K:=K) (W.part.put t x) ∘ W.part.put t = Layer.delta x := by
    funext z
    have eq : W.part.put t z = W.part.put t x ↔ z = x := by
      constructor
      · intro h
        have e := congrArg W.part.get h
        rw [W.part.left,W.part.left] at e
        exact eq_of_heq (Sigma.mk.inj e).2
      · exact congrArg _
    simp only [Function.comp_apply,Layer.delta,eq]
  have restrict := W.restrict (Layer.delta (W.part.put t x)) t
  rw [pull] at restrict
  exact (congrFun restrict y).trans ((W.setup t).read_valid q w valid x y input)

theorem read_history (x y : Space (W.readers t))
    (w : PackedHistory.History (W.setup t).batches)
    (input : (W.setup t).Valid (coordLabels (roots (W.readers t)) x) w) :
    W.reset.action (Layer.delta (W.part.put t x)) (W.part.put t y) =
      (W.setup t).across ((W.setup t).canonical w) x y :=
  W.read_entry t _ x y w ((W.setup t).canonical_valid w _ input) input

theorem different_parts (v : W.X) (ne : t ≠ v) (x : Space (W.readers t)) (y : Space (W.readers v)) :
    W.reset.action (Layer.delta (W.part.put t x)) (W.part.put v y) = 0 := by
  have pull : Layer.delta (K:=K) (W.part.put t x) ∘ W.part.put v = fun _ => 0 := by
    funext z
    apply ite_eq_right
    intro hit
    have e := congrArg W.part.get hit
    rw [W.part.left,W.part.left] at e
    exact ne (Sigma.mk.inj e).1.symm
  have restrict := W.restrict (Layer.delta (W.part.put t x)) v
  rw [pull,((W.setup v).control.product_linear _).zero] at restrict
  exact congrFun restrict y

end WindowData
end ThinMatmul.ReaderPolicy
