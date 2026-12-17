import ThinMatmul.ReaderResidueOff
import ThinMatmul.WindowDigit

/-!
# A split with a common active shape at one digit

Fix the active shared index, the passive index and the residual class.
The formula reads one repetition at a time. In the off-diagonal corner
it divides the repetition by the arriving width, substitutes the new
digit and reads the corresponding shared-index block. The row then
uses precisely the lower or inverse-transposed correction.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.SpareCopies (Op Linear Vec plus scale)
open ThinMatmul.Layer (delta)
universe u
variable {K : Type u} [CommRing K] {N m : Nat}

structure Site (D : Digits N m) (k : Fin m) (p : Shape N) where
  h : Nat
  positive : 0 < h
  div : p.d ∣ h
  len : p.L = (D.n k+1)*h
  ready : Ready (D.second k) (D.n k) p.v

namespace Site
variable {D : Digits N m} {k : Fin m} {p : Shape N} (a : Site D k p)

abbrev Place (D : Digits N m) (p : Shape N) :=
  Sigma (Window.Point (D := D) (fun _ => p))

def degree :
    Iso {i : Fin p.L // label p.positive i.val = p.t}
      (Fine p.positive a.h p.t × Fin (D.n k+1)) := by
  rw [a.len]
  exact monomial p.positive a.positive a.div p.t (D.n k+1)

def swapped (z : Place D p) := route (D.pos k) a.ready (z.1 k,z.2.1)

def returnedZero (D : Digits N m) (k : Fin m) : Fin (returned (D.second k) (D.second k) (D.n k)) :=
  ⟨0,Nat.mul_pos (Nat.succ_pos _) (by unfold mult; split <;> omega)⟩

def sourceLabel (z : Place D p) : D.Labels :=
  D.replace k z.1 (emit (D.pos k) a.ready (D.second k) (a.swapped z).2 (returnedZero D k)).1

def source (z : Place D p) (i : Local (D.second k) (D.second k) (D.n k)) : Place D p :=
  let r := a.degree.run z.2.2.2
  let b := block (width_pos (D.pos k)) (a.ready (D.second k)) (a.swapped z).2
  ⟨a.sourceLabel z,join (a.ready (D.second k)) b i.1,z.2.2.1,a.degree.undo (r.1,i.2)⟩

theorem source_routed (z : Place D p) (e : (z.1 k).fst = !(D.second k)) :
    Window.Routed D k z.1 (a.sourceLabel z) := by
  refine ⟨D.there _ _ _,.inr ⟨p.v,a.ready,z.2.1,D.second k,returnedZero D k,?_,?_⟩⟩
  · exact .inr ⟨by rw [e]; simp,rfl⟩
  · exact D.here _ _ _

theorem source_differs (z : Place D p) (e : (z.1 k).fst = !(D.second k)) :
    a.sourceLabel z ≠ z.1 := by
  intro h
  have eq := congrArg (fun x : D.Labels => (x k).fst) h
  simp only [sourceLabel,D.here,emit,e] at eq
  simp at eq

def spill (x : Vec K (Place D p)) (z : Place D p) : K :=
  if (z.1 k).fst = !(D.second k) then
    let y := digit (width_pos (D.pos k)) (a.ready (!(D.second k))) z.2.1
    off (D.pos k) (D.second k) (fun i => x (a.source z i)) (y,(a.degree.run z.2.2.2).2)
  else 0

theorem spill_linear : Linear (a.spill (K := K)) := by
  constructor
  · intro x y
    funext z
    simp only [spill,plus]
    split
    · exact congrFun ((off_linear (D.pos k) (D.second k)).add
        (fun i => x (a.source z i)) (fun i => y (a.source z i))) _
    · exact (AddCommMonoid.zero_add _).symm
  · intro c x
    funext z
    simp only [spill,scale]
    split
    · exact congrFun ((off_linear (D.pos k) (D.second k)).mul c
        (fun i => x (a.source z i))) _
    · exact (Semiring.mul_zero _).symm

theorem spill_support (z i : Place D p) (nz : a.spill (delta (K := K) i) z ≠ 0) :
    i.1 ≠ z.1 ∧ Window.Routed D k z.1 i.1 := by
  unfold spill at nz
  split at nz
  · rename_i e
    have hit : i.1 = a.sourceLabel z := by
      by_cases h : i.1 = a.sourceLabel z
      · exact h
      have absent : (fun j => delta (K := K) i (a.source z j)) = (fun _ => 0) := by
        funext j
        exact ite_eq_right (fun eq => h (congrArg Sigma.fst eq.symm))
      rw [absent,(off_linear (D.pos k) (D.second k)).zero] at nz
      contradiction
    rw [hit]
    exact ⟨a.source_differs z e,a.source_routed z e⟩
  · contradiction

def diag (K : Type u) [CommRing K] :
    Window.Diagonal K (Window.Point (D := D) (fun _ => p)) :=
  fun x => readerMatrix K (D.second k) (x k).fst (D.pos k) a.positive p a.div a.len
    (a.ready (x k).fst)

def action : Op K (Place D p) :=
  fun x => plus ((Window.onParts (a.diag K)).f x) (a.spill x)

theorem action_linear : Linear (a.action (K := K)) := by
  constructor
  · intro x y
    simp only [action,(Window.onParts _).lf.add,a.spill_linear.add]
    funext z
    simp only [plus]
    grind
  · intro c x
    simp only [action,(Window.onParts _).lf.mul,a.spill_linear.mul]
    funext z
    simp only [plus,scale]
    grind

theorem agrees (z i : Place D p) (e : i.1 = z.1) :
    a.action (delta (K := K) i) z = (Window.onParts (a.diag K)).f (delta i) z := by
  have zero : a.spill (delta (K := K) i) z = 0 := by
    by_cases h : a.spill (delta (K := K) i) z = 0
    · exact h
    · exact False.elim ((a.spill_support z i h).1 e)
  exact (congrArg (_ + ·) zero).trans (Semiring.add_zero _)

theorem routed (z i : Place D p) (nz : a.action (delta (K := K) i) z ≠ 0) :
    Window.Routed D k z.1 i.1 := by
  by_cases hit : i.1 = z.1
  · rw [hit]; exact ⟨fun _ _ => rfl,.inl rfl⟩
  have outside : Window.part (delta (K := K) i) z.1 = (fun _ => 0) := by
    funext j
    apply ite_eq_right
    intro e
    have eq := congrArg Sigma.fst e.symm
    exact hit eq
  have zero : (Window.onParts (a.diag K)).f (delta i) z = 0 := by
    change (a.diag K z.1).f (Window.part (delta i) z.1) z.2 = 0
    rw [outside,(a.diag K z.1).lf.zero]
  unfold action plus at nz
  rw [zero,AddCommMonoid.zero_add] at nz
  exact (a.spill_support _ _ nz).2

def split (K : Type u) [CommRing K] :
    Window.Split (D := D) K (fun _ => p) :=
  ⟨k,a.action,a.action_linear,a.diag K,a.agrees,a.routed⟩

end Site
end ThinMatmul.ReaderResidue
