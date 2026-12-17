import ChainRouteGrid

/-! No entry connects distinct repetitions, fine residues or passive
indices. The result concerns all pairs of classes. -/
namespace ThinMatmul.ReaderResidue
open Lean.Grind ReaderSwap
universe u
variable {K : Type u} [CommRing K] {N m : Nat} {D : Digits N m}
    {k : Fin m} {P : Shape N}

namespace Site
variable (a : Site D k P) (l : D.Labels) (i i' : Fin P.w) (j j' : Fin P.v) (r r' : a.Residue)

theorem diag_hit (q : Bool) (x z : Row D k q)
    (nz : (readerMatrix K (D.second k) q (D.pos k) a.positive P a.div a.len (a.ready q)).f
        (Layer.delta (a.localPoint i j r q x)) (a.localPoint i' j' r' q z) ≠ 0) :
    i = i' ∧ block (width_pos (D.pos k)) (a.ready q) j =
        block (width_pos (D.pos k)) (a.ready q) j' ∧ r = r' := by
  unfold readerMatrix at nz
  dsimp only at nz
  rw [transpose_at] at nz
  obtain ⟨d,L,v,w,hd,t,hL,hv,hw⟩ := P
  obtain ⟨h,hh,dv,len,ready⟩ := a
  change L = _ at len
  subst L
  apply mark_hit (K:=K) (D.pos k) hh dv ready _ _ _ _ r r' q x z
  cases q <;> exact nz

theorem same_flag (q : Bool) (e : a.flag l j q = a.flag l j' q) :
    digit (width_pos (D.pos k)) (a.ready q) j = digit (width_pos (D.pos k)) (a.ready q) j' := by
  have h := congrFun e k
  simp only [flag,Digits.here] at h
  exact eq_of_heq (Sigma.mk.inj h).2

theorem cell_agree {q b : Bool} (x : Row D k q) (z : Row D k b)
    (e : a.cell l i j r q x = a.cell l i' j' r' b z) : i = i' ∧ j = j' ∧ r = r' := by
  have rep := congrArg a.swapped e
  rw [cell_route,cell_route] at rep
  have rr := congrArg (fun z : Place D P => a.degree.run z.2.2.2) e
  simp only [cell,localPoint,a.degree.right] at rr
  exact ⟨congrArg (fun y : Place D P => y.2.2.1) e,(Prod.mk.inj rep).2,(Prod.mk.inj rr).1⟩

theorem diag_support (q b : Bool) (x : Row D k q) (z : Row D k b)
    (nz : (Window.onParts (a.diag K)).f (Layer.delta (a.cell l i j r q x))
        (a.cell l i' j' r' b z) ≠ 0) : i = i' ∧ j = j' ∧ r = r' := by
  have flags : a.flag l j q = a.flag l j' b := by
    apply Classical.byContradiction
    intro ne
    have miss : Window.part (I:=Window.Point (D:=D) (fun _ => P))
        (Layer.delta (K:=K) (a.cell l i j r q x)) (a.flag l j' b) = fun _ => 0 := by
      funext t
      apply ite_eq_right
      intro eq
      exact ne (congrArg Sigma.fst eq.symm)
    apply nz
    change (a.diag K (a.flag l j' b)).f (Window.part _ (a.flag l j' b)) _ = _
    rw [miss,(a.diag K (a.flag l j' b)).lf.zero]
  have eq : q = b := by
    have h := congrArg (fun w : D.Labels => (w k).fst) flags
    simpa [flag] using h
  subst b
  have atInput : Window.part (I:=Window.Point (D:=D) (fun _ => P))
      (Layer.delta (K:=K) (a.cell l i j r q x)) (a.flag l j' q) =
        Layer.delta (a.localPoint i j r q x) := by
    rw [← flags]
    funext t
    simp [Window.part,cell,Layer.delta]
  have fm : a.diag K (a.flag l j' q) =
      readerMatrix K (D.second k) q (D.pos k) a.positive P a.div a.len (a.ready q) :=
    congrArg (fun b => readerMatrix K (D.second k) b (D.pos k) a.positive P a.div a.len
      (a.ready b)) (show (a.flag l j' q k).fst = q by simp [flag])
  change (a.diag K (a.flag l j' q)).f
    (Window.part _ (a.flag l j' q)) (a.localPoint i' j' r' q z) ≠ 0 at nz
  rw [fm,atInput] at nz
  obtain ⟨hi,hb,hr⟩ := a.diag_hit _ _ _ _ _ _ _ _ _ nz
  have hd := a.same_flag l j j' q flags
  have hj := join_block_digit (width_pos (D.pos k)) (a.ready q) j
  rw [hb,hd,join_block_digit] at hj
  exact ⟨hi,hj.symm,hr⟩

theorem hit (q b : Bool) (x : Row D k q) (z : Row D k b)
    (nz : a.action (Layer.delta (K:=K) (a.cell l i j r q x)) (a.cell l i' j' r' b z) ≠ 0) :
    i = i' ∧ j = j' ∧ r = r' := by
  apply Classical.byContradiction
  intro miss
  apply nz
  let src := a.cell l i j r q x
  let dst := a.cell l i' j' r' b z
  have hz : (Window.onParts (a.diag K)).f (Layer.delta src) dst = 0 :=
    Classical.byContradiction (fun bad => miss (a.diag_support l i i' j j' r r' q b x z bad))
  change (Window.onParts (a.diag K)).f (Layer.delta src) dst + a.spill (Layer.delta src) dst = 0
  rw [hz,AddCommMonoid.zero_add]
  have zero : (fun y => Layer.delta (K:=K) src (a.source dst y)) = fun _ => 0 := by
    funext y
    apply ite_eq_right
    intro eq
    unfold dst at eq
    rw [source_cell] at eq
    exact miss (a.cell_agree l i i' j j' r r' _ _ eq.symm)
  unfold spill
  split
  · rw [zero,(off_linear (D.pos k) (D.second k)).zero]
  rfl

end Site

namespace Safe
variable {p : D.Labels → Shape N} (f : Rounds D k p) (c : Safe D k) (l : D.Labels)
    (i i' : Fin c.toChoice.active.shape.w) (j j' : Fin c.toChoice.active.shape.v)
    (r r' : c.toChoice.active.site.Residue)

theorem support (q b : Bool) (x : Site.Row D k q) (z : Site.Row D k b)
    (e : f.select l = some c.toChoice)
    (nz : (f.split K).map (Layer.delta (c.outgoing f l i j r q x e)) (c.incoming f l i' j' r' b z e) ≠ 0) :
    i = i' ∧ j = j' ∧ r = r' := by
  have same : Earlier D k (c.toChoice.active.site.flag l j' b)
      (c.toChoice.active.site.flag l j q) := fun v hv =>
    (c.toChoice.active.site.early l j' b v hv).symm.trans (c.toChoice.active.site.early l j q v hv)
  apply c.toChoice.active.site.hit (K:=K) l i i' j j' r r' q b x z
  intro zero
  apply nz
  exact (f.active_delta c _ _ (c.flag_select f l j' b e) (c.flag_select f l j q e)
    same q _ _).trans zero

end Safe
end ThinMatmul.ReaderResidue
