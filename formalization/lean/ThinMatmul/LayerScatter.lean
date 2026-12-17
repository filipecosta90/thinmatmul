import ThinMatmul.LayerSplitEntry

/-!
# Scattering irregular subsets of a tensor basis

A scheduled finite set of columns is injected into a larger
basis. The second pass can ignore the complementary columns,
so the first is free to use a dummy source at those positions.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.Panel
universe u
variable {K : Type u} [Field K] {I J : Type} [DecidableEq I] [DecidableEq J]

structure Scatter (I J : Type) where
  keys : List I
  nd : keys.Nodup
  col : I → J
  inj : ∀ x ∈ keys, ∀ y ∈ keys, col x = col y → x = y

namespace Scatter
variable (f : Scatter I J)

def find (j : J) : Option I := f.keys.find? fun i => decide (f.col i = j)

theorem eq (j : J) (v : I → K) (base : I) :
    (if (f.find j).isSome then v ((f.find j).getD base) else 0) =
    total f.keys (fun i => if f.col i = j then v i else 0) := by
  cases e : f.find j with
  | none =>
    have h := List.find?_eq_none.mp e
    symm
    refine Eq.trans ?_ (total_zero f.keys)
    apply total_congr
    intro i hi
    exact ite_eq_right fun eq => h _ hi (_root_.decide_eq_true eq)
  | some i =>
    have hi : i ∈ f.keys := List.mem_of_find?_eq_some e
    have eq := List.find?_some e
    have found : f.col i = j := _root_.of_decide_eq_true eq
    symm
    refine Eq.trans ?_ (BatchRestriction.select _ f.nd i hi v)
    apply total_congr
    intro k hk
    have h : f.col k = j ↔ i = k :=
      ⟨fun h => f.inj _ hi _ hk (found.trans h.symm),fun h => by subst k; exact found⟩
    simp only [h]

theorem sum (s : Schedule J) (hs : s.entries.Nodup) (v : I → K) (base : I) (a : J → K) :
    total s.entries (fun j => a j *
      (if (f.find j).isSome then v ((f.find j).getD base) else 0)) =
    total f.keys (fun i => a (f.col i) * v i) := by
  simp only [f.eq _ v base, ← BatchRestriction.pull]
  rw [exchange]
  apply total_congr
  intro i _
  refine Eq.trans ?_ ((total_delta s.entries hs (f.col i) _).trans
    (ite_eq_left (s.covers _)))
  apply total_congr
  intro j _
  split
  · rename_i h; rw [h]
  · rw [Semiring.mul_zero]

end Scatter
end ThinMatmul.Layer
