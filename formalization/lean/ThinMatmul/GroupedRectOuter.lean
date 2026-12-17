import ThinMatmul.GroupedRectPorts

/-! Extend an outer formula with d product ports to x by y blocks
and y by z right inputs. The three maps run independently on the
block positions. Their charges are x*y, y*z and x*z copies. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind Transpose ScanCircuit MultiTensor OuterBlocks FiniteFormula
open Renaming (pack swap rename)
universe w
variable {K : Type w} [CommRing K] {a b k x y z d : Nat}

abbrev Outer (K : Type w) [CommRing K] (a b k d : Nat) :=
  Restriction (diag K (List.finRange d)) (OuterBlocks.matrix K a b k)

noncomputable section
open scoped Classical

variable (R : Outer K a b k d)

def lift (x y z : Nat) : Sub K d x y z (a*x) (b*y) (k*z) :=
  (R.keep (distinct K x y z)).thenDo (join K a b k x y z)

structure Ports where
  left : Network K (Grid a b) (Fin d)
  right : Network K (Grid b k) (Fin d)
  out : Network K (Fin d) (Grid a k)
  left_ok : ∀ X j, left.eval X j =
    sumOn (grid a b).entries (fun i => R.maps.left i j * X i)
  right_ok : ∀ Y j, right.eval Y j =
    sumOn (grid b k).entries (fun i => R.maps.right i j * Y i)
  out_ok : ∀ Z o, out.eval Z o =
    sumOn (List.finRange d) (fun j => R.maps.out o j * Z j)

def coefficient (F : Grid a b → Fin d → K) (i : Grid (a*x) (b*y)) (j : Block d x y) :=
  F (unpair i).1 j.1 * delta (unpair i).2 j.2

theorem left_entry (i : Grid (a*x) (b*y)) (j : Block d x y) :
    (lift R x y z).maps.left i j = coefficient R.maps.left i j := by
  refine Eq.trans ?_ (pick _ ((distinct K a b k).prod (distinct K x y z)).1 (unpair i) (listed i)
    (fun q => R.maps.left q.1 j.1 * delta (I := Grid x y) q.2 j.2))
  apply congr_sum
  intro q _
  simp only [OuterBlocks.join,route,Restriction.keep,
    Restriction.parallel,Maps.prod,Restriction.pass,delta,id_eq]
  congr 3

theorem right_entry (i : Grid (b*y) (k*z)) (j : Block d y z) :
    (lift R x y z).maps.right i j = coefficient R.maps.right i j := by
  refine Eq.trans ?_ (pick _ ((distinct K a b k).prod (distinct K x y z)).2.1 (unpair i) (listed i)
    (fun q => R.maps.right q.1 j.1 * delta (I := Grid y z) q.2 j.2))
  apply congr_sum
  intro q _
  simp only [OuterBlocks.join,route,Restriction.keep,
    Restriction.parallel,Maps.prod,Restriction.pass,delta,id_eq]
  congr 3

theorem out_entry (i : Grid (a*x) (k*z)) (j : Block d x z) :
    (lift R x y z).maps.out i j = coefficient R.maps.out i j := by
  refine Eq.trans ?_ (pick _ ((distinct K a b k).prod (distinct K x y z)).2.2 (unpair i) (listed i)
    (fun q => R.maps.out q.1 j.1 * delta (I := Grid x z) q.2 j.2))
  apply congr_sum
  intro q _
  simp only [OuterBlocks.join,route,Restriction.keep,
    Restriction.parallel,Maps.prod,Restriction.pass,delta,id_eq]
  congr 3

end
end ThinMatmul.GroupedRect.Combine
