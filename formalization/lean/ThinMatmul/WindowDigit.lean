import ThinMatmul.ReaderResidueSlots
import ThinMatmul.WindowMatrix
import ThinMatmul.WindowShearParallel

/-!
# Compiling a reader window from its routed matrix entries

Only one digit is eligible at a step. A skipped move may have only
diagonal entries. The sizes of the working parts can vary with all
the digits. The global number of digit tuples is absent from the
predecessor bound.
-/
namespace ThinMatmul.Window
open Lean.Grind ThinMatmul.Layer ThinMatmul.SpareCopies
open ThinMatmul.ReaderResidue (Digits Shape parts)
open ThinMatmul.ReaderSwap
universe u v
variable {K : Type u} [CommRing K] {N m : Nat} {D : Digits N m}

def Routed (D : Digits N m) (k : Fin m) (x y : D.Labels) : Prop :=
  (∀ i, i ≠ k → y i = x i) ∧ (y k = x k ∨
    ∃ (v : Nat) (d : Ready (D.second k) (D.n k) v) (t : Fin v)
      (b : Bool) (c : Fin (returned (D.second k) b (D.n k))),
      allowed (D.second k) (x k).fst b ∧
      y k = (emit (D.pos k) d b (route (D.pos k) d (x k,t)).2 c).1)

theorem routed_support {k : Fin m} {x y : D.Labels} (h : Routed D k x y) :
    y = x ∨ y ∈ D.near k x := by
  obtain ⟨other,r⟩ := h
  have same (e : y k = x k) : y = x := funext fun i => by
    by_cases he : i = k
    · subst i; exact e
    · exact other i he
  rcases r with eq | ⟨v,d,t,b,c,hb,out⟩
  · exact .inl (same eq)
  rcases route_grade (D.pos k) d (x k,t) b c hb with q | q
  · exact .inl (same (out.trans q.1))
  · apply Or.inr
    apply (D.mem_near k x y).mpr
    refine ⟨other,?_⟩
    unfold Digits.gradeAt
    rw [out]
    exact q

abbrev Point (p : D.Labels → Shape N) := fun x => (p x).Point

structure Split (K : Type u) [CommRing K] {N m : Nat} {D : Digits N m}
    (p : D.Labels → Shape N) [DecidableEq (Sigma (Point p))] where
  k : Fin m
  map : Op K (Sigma (Point p))
  linear : Linear map
  diag : Diagonal K (Point p)
  agrees : ∀ s i : Sigma (Point p), i.1 = s.1 → map (delta i) s = (onParts diag).f (delta i) s
  routed : ∀ s i : Sigma (Point p), map (delta i) s ≠ 0 → Routed D k s.1 i.1

namespace Split
variable {p : D.Labels → Shape N} [DecidableEq (Sigma (Point p))]
    (hN : 2 ≤ N)

def matrix (s : Split K p) : Matrix K (Point p) (D.near s.k) :=
  ⟨s.map,s.linear,s.diag,s.agrees,fun x y h => routed_support (s.routed x y h)⟩

def move (s : Split K p) : Move K (Point p) (N^5) :=
  s.matrix.move D.schedule (parts p) (D.short hN s.k)

theorem exact_move (s : Split K p) : (s.move hN).apply = s.map :=
  s.matrix.exact_apply D.schedule (parts p) (D.short hN s.k)

variable (l : List (Split K p))

def corrections := steps (parts p) (unit K (Point p)) (l.map (move hN))
def diagonal := finish (unit K (Point p)) (l.map (move hN))

def original : List (Split K p) → Op K (Sigma (Point p))
  | [] => id
  | s::ss => s.map ∘ original ss

theorem product_eq : product (l.map (move hN)) = original l := by
  induction l with
  | nil => rfl
  | cons s ss ih => rw [List.map_cons,product,exact_move,ih,original]

theorem evaluate (v : Vec K (Sigma (Point p))) :
    Layer.run (corrections hN l) ((onParts (diagonal hN l)).f v) =
    original l v := by
  rw [corrections,diagonal,Window.run,product_eq]

theorem depth : (corrections hN l).length = l.length :=
  (Window.length _ _ _).trans (List.length_map _)

theorem grades (f : Step K (Sigma (Point p)) (N^5 * N^192))
    (hf : f ∈ corrections hN l) (s : Sigma (Point p)) :
    (f s).main = (s,1) ∧ (f s).extra.length ≤ N^197 ∧
    ∀ a ∈ (f s).extra, D.score a.1.1 = D.score s.1 + 1 := by
  obtain ⟨b,hb,h⟩ := edges _ _ _ _ hf
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
  exact ⟨(h s).1,Nat.le_trans (f s).fit (Nat.le_of_eq (Nat.pow_add N 5 192).symm),
    fun a ha => D.raises t.k _ _ ((h s).2 a ha)⟩

end Split
end ThinMatmul.Window
