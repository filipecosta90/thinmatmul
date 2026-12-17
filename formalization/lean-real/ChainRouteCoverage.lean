import ChainRouteAll

/-! Every active row and every returned column is covered. The other
digit positions may be arbitrary and may include skipped digits. -/
namespace ThinMatmul.ReaderResidue
open ReaderSwap
variable {N m : Nat} {D : Digits N m} {k : Fin m} {P : Shape N}

theorem Site.full (a : Site D k P) (l y : D.Labels) (eq : ∀ v, v ≠ k → l v = y v)
    (q : Bool) (hq : (y k).fst = q) (p : P.Point) :
    ∃ i j r x, a.flag l j q = y ∧ a.localPoint i j r q x = p := by
  obtain ⟨j,he⟩ : ∃ j, y k = (⟨q,j⟩ : D.Value k) := by
    subst q
    exact ⟨_,rfl⟩
  let b := block (width_pos (D.pos k)) (a.ready q) p.1
  let d := digit (width_pos (D.pos k)) (a.ready q) p.1
  let u := a.degree.run p.2.2
  refine ⟨p.2.1,join (a.ready q) b j,u.1,(d,u.2),?_,?_⟩
  · funext v
    by_cases h : v = k
    · subst v
      simp [flag,he]
    exact (D.there _ _ _ _ h).trans (eq v h)
  simp only [localPoint,block_join]
  exact Prod.ext (join_block_digit _ _ _) (Prod.ext rfl (a.degree.left _))

theorem Safe.cover (c : Safe D k) (l y : D.Labels) (eq : ∀ v, v ≠ k → l v = y v)
    (q : Bool) (hq : (y k).fst = q) (p : (c.child q).Point) :
    ∃ i j r x, c.toChoice.active.site.flag l j q = y ∧ c.sent i j r q x = p := by
  let ret := c.toChoice.active.returns q (c.fits q)
  obtain ⟨i,j,r,x,flag,pt⟩ := c.toChoice.active.site.full l y eq q hq (ret.undo p)
  exact ⟨i,j,r,x,flag,(congrArg ret.run pt).trans (ret.right p)⟩

theorem Safe.same (c : Safe D k) {p : D.Labels → Shape N} (f : Rounds D k p)
    (l : D.Labels) (i : Fin c.toChoice.active.shape.w) (j : Fin c.toChoice.active.shape.v)
    (r : c.toChoice.active.site.Residue) (q : Bool) (x : Site.Row D k q)
    (e : f.select l = some c.toChoice) :
    c.outgoing f l i j r q x e = c.incoming f l i j r q x e := by
  simp only [outgoing,incoming,sent,c.put_returned]

end ThinMatmul.ReaderResidue
