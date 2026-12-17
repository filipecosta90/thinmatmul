import ChainRouteAll
import ChainRouteRelease

/-! Read off the row and column arguments of the routed split from
the chart, including the exact monomial and both physical indices. -/
namespace ThinMatmul.ReaderResidue
open ReaderSwap PackedBranch.Parallel
variable {N m L a b u₀ : Nat} {D : Digits N m} {k : Fin m} {s : Bool}

theorem Site.in_degree {P : Shape N} (a : Site D k P) (i : Fin P.w) (j : Fin P.v)
    (r : a.Residue) (q : Bool) (x : Row D k q) :
    (a.localPoint i j r q x).2.2.val.val = pos r.val x.2.val := by
  obtain ⟨d,L,v,w,hd,t,hl,hu,hw⟩ := P
  obtain ⟨h,hh,dv,eq,ready⟩ := a
  change L = _ at eq
  subst L
  rfl

namespace Safe
variable (c : Safe D k) (l : D.Labels)
    (i : Fin c.toChoice.active.shape.w) (j : Fin c.toChoice.active.shape.v)
    (r : c.toChoice.active.site.Residue)

theorem raw_parent (hs : D.second k = s)
    (len : L = (D.n k+1)*c.toChoice.active.site.h)
    (q : Bool) (x : Site.Row D k q) :
    let hn := D.pos k
    let w := c.toChoice.activeSize
    let hv := ready_rounded s (D.n k) w
    let a := c.toChoice.active.site
    let u := transport hs x
    let out := unrouted hn hv (round_loss hn s w).1 (coordinate hn ⟨q,u.1⟩,c.rep j hs)
    let p := a.localPoint i j r q x
    (here len r.val u.2).val = p.2.2.val.val ∧
      out.1.1 = (a.flag l j q k).1 ∧ out.1.2.val = (a.flag l j q k).2.val ∧
      out.2.val = p.1.val ∧ p.2.1 = i := by
  subst s
  intro hn w hv a u out p
  have e : out = (a.flag l j q k, Fin.castLE (round_loss hn (D.second k) w).1 p.1) :=
    a.cell_physical l i j r q x _
  rw [e]
  exact ⟨(a.in_degree i j r q x).symm,rfl,rfl,rfl,rfl⟩

theorem raw_child (hs : D.second k = s) (q : Bool) (x : Site.Row D k q) :
    let hn := D.pos k
    let w := c.toChoice.activeSize
    let hv := ready_rounded s (D.n k) w
    let a := c.toChoice.active.site
    let u := transport hs x
    let out := receive hn hv q (u.2,Site.copyNumber hn q u,c.rep j hs)
    let p := c.sent i j r q x
    pos (if q then r.val.rev else r.val) (Site.childNumber hn q u).val = p.2.2.val.val ∧
      q = (a.flag l j q k).1 ∧ out.1.val = (a.flag l j q k).2.val ∧
      out.2.val = p.1.val ∧ p.2.1 = i := by
  subst s
  dsimp only
  rw [c.released, Site.flag,D.here]
  cases q <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem raw_first (hs : D.second k = false)
    (size : u₀+a = a1 false (D.n k)*c.toChoice.active.site.h)
    (q : Bool) (x : Site.Row D k q) :
    let b := Site.firstChild (D.pos k) size
      (ready_rounded false (D.n k) c.toChoice.activeSize) (c.rep j hs) r.val q (transport hs x)
    let p := c.sent i j r q x
    let y := c.toChoice.active.site.flag l j q k
    b.1.val = p.2.2.val.val ∧ q = y.1 ∧ b.2.1.val = y.2.val ∧
      b.2.2.val = p.1.val ∧ p.2.1 = i := by
  cases q <;> exact c.raw_child l i j r hs _ x

theorem raw_second (hs : D.second k = true)
    (size : b+a = D.n k*c.toChoice.active.site.h)
    (q : Bool) (x : Site.Row D k q) :
    let y := Site.secondChild (D.pos k) size
      (ready_rounded true (D.n k) c.toChoice.activeSize) (c.rep j hs) r.val q (transport hs x)
    let p := c.sent i j r q x
    let z := c.toChoice.active.site.flag l j q k
    y.1.val = p.2.2.val.val ∧ q = z.1 ∧ y.2.1.val = z.2.val ∧
      y.2.2.val = p.1.val ∧ p.2.1 = i := by
  cases q <;> exact c.raw_child l i j r hs _ x

end Safe
end ThinMatmul.ReaderResidue
