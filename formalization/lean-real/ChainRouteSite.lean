import ThinMatmul.PackedBranchExchange
import ThinMatmul.ReaderResidueAdvance

/-! Coordinates for one active site. The same address serves as a parent
cell and, on the next chart, as a coefficient of the returned child. -/
namespace ThinMatmul.ReaderResidue.Site
open Lean.Grind ReaderSwap
open PackedBranch.Parallel (identify_coord unrouted)
universe u
variable {K : Type u} [CommRing K] {N m : Nat} {D : Digits N m}
    {k : Fin m} {P : Shape N} (a : Site D k P)

abbrev Row (D : Digits N m) (k : Fin m) (q : Bool) := Local (D.second k) q (D.n k)
abbrev Residue := Fine P.positive a.h P.t

def flag (l : D.Labels) (j : Fin P.v) (q : Bool) : D.Labels :=
  D.replace k l ⟨q,digit (width_pos (D.pos k)) (a.ready q) j⟩

def localPoint (i : Fin P.w) (j : Fin P.v) (r : a.Residue) (q : Bool) (x : Row D k q) :
    P.Point :=
  (join (a.ready q) (block (width_pos (D.pos k)) (a.ready q) j) x.1,
    i,a.degree.undo (r,x.2))

def cell (l : D.Labels) (i : Fin P.w) (j : Fin P.v) (r : a.Residue) (q : Bool) (x : Row D k q) :
    Place D P := ⟨a.flag l j q,a.localPoint i j r q x⟩

variable (l : D.Labels) (i : Fin P.w) (j : Fin P.v) (r : a.Residue)

theorem cell_route (q : Bool) (x : Row D k q) :
    a.swapped (a.cell l i j r q x) = (⟨q,x.1⟩,j) := by
  change route (D.pos k) a.ready (a.flag l j q k,(a.localPoint i j r q x).1) = _
  unfold flag
  rw [D.here]
  simp [localPoint,route,swap]

theorem cell_physical (q : Bool) (x : Row D k q) {w : Nat} (crop : P.v ≤ w) :
    unrouted (D.pos k) a.ready crop (coordinate (D.pos k) ⟨q,x.1⟩,j) =
      (a.flag l j q k, Fin.castLE crop (a.localPoint i j r q x).1) := by
  unfold unrouted
  rw [identify_coord]
  simp [localPoint,flag,route,swap]

theorem cell_injective (q : Bool) (x y : Row D k q)
    (h : a.cell l i j r q x = a.cell l i j r q y) : x = y := by
  have e := congrArg a.swapped h
  rw [cell_route,cell_route] at e
  have h' := congrArg (fun z : Place D P => a.degree.run z.2.2.2) h
  simp only [cell,localPoint,a.degree.right] at h'
  exact Prod.ext (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).1).2) (Prod.mk.inj h').2

theorem source_cell (q : Bool) (z : Row D k q) (x : Row D k (D.second k)) :
    a.source (a.cell l i j r q z) x = a.cell l i j r _ x := by
  unfold source sourceLabel
  rw [a.cell_route]
  have eq : (a.cell l i j r q z).fst = a.flag l j q := rfl
  have step : a.degree.run (a.cell l i j r q z).snd.2.2 = (r,z.2) :=
    a.degree.right _
  rw [eq,step]
  refine Sigma.ext ?_ (by rfl)
  funext v
  by_cases hv : k = v
  · subst v; simp [flag,emit,cell,redistribute]
  simp [cell,flag,Digits.replace,hv]

theorem diagonal (q : Bool) (x z : Row D k q) :
    a.action (Layer.delta (K:=K) (a.cell l i j r q x)) (a.cell l i j r q z) =
      (readerMatrix K (D.second k) q (D.pos k) a.positive P a.div a.len (a.ready q)).f
        (Layer.delta (a.localPoint i j r q x)) (a.localPoint i j r q z) := by
  rw [a.agrees (a.cell l i j r q z) (a.cell l i j r q x) rfl]
  have step (u : P.Point) : Window.part (I:=Window.Point (D:=D) (fun _ => P))
      (Layer.delta (K:=K) (a.cell l i j r q x)) (a.flag l j q) u =
        Layer.delta (a.localPoint i j r q x) u := by
    simp [Window.part,cell,Layer.delta]
  change (a.diag K (a.flag l j q)).f (Window.part _ (a.flag l j q)) _ = _
  rw [funext step]
  exact congrArg (fun t => (readerMatrix K (D.second k) t (D.pos k) a.positive P
      a.div a.len (a.ready t)).f (Layer.delta (a.localPoint i j r q x)) (a.localPoint i j r q z))
    (show (a.flag l j q k).fst = q by simp [flag])

theorem off_diagonal (x : Row D k (D.second k)) (z : Row D k (!(D.second k))) :
    a.action (Layer.delta (K:=K) (a.cell l i j r _ x)) (a.cell l i j r _ z) =
      off (D.pos k) (D.second k) (MultiTensor.delta x) z := by
  let u := a.cell l i j r _ x
  let v := a.cell l i j r _ z
  have h : u.1 ≠ v.1 := by
    intro e
    have := congrArg (fun f : D.Labels => (f k).fst) e
    simp [u,v,cell,flag] at this
  have miss : Window.part (I:=Window.Point (D:=D) (fun _ => P))
      (Layer.delta (K:=K) u) v.1 = fun _ => 0 := by
    funext t
    apply ite_eq_right
    intro eq
    have ne := congrArg Sigma.fst eq.symm
    exact h ne
  change (a.diag K v.1).f (Window.part (Layer.delta u) v.1) v.2 +
    a.spill (Layer.delta u) v = _
  rw [miss,(a.diag K v.1).lf.zero,AddCommMonoid.zero_add]
  have e : (v.1 k).fst = !(D.second k) := by simp [v,cell,flag]
  have read : (fun y => Layer.delta (K:=K) u (a.source v y)) = MultiTensor.delta x := by
    funext y
    unfold u v
    rw [source_cell]
    have iff : a.cell l i j r _ y = a.cell l i j r _ x ↔ x = y :=
      ⟨fun g => (a.cell_injective l i j r _ _ _ g).symm, fun g => g ▸ rfl⟩
    simp only [Layer.delta,MultiTensor.delta,iff]
  have row : digit (width_pos (D.pos k)) (a.ready (!(D.second k))) v.snd.1 = z.1 :=
    digit_join .. 
  have d : a.degree.run v.snd.2.2 = (r,z.2) := a.degree.right _
  simp only [spill,e,ite_true,row,read,d]

end ThinMatmul.ReaderResidue.Site
