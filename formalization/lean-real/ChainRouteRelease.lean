import ChainRouteEntry

/-! Read the next shared index and monomial directly from the child
position returned by the active chart. -/
namespace ThinMatmul.ReaderResidue
open ReaderSwap
open Copies (combine major minor)
open PackedBranch.Parallel (receive)
variable {N m d h n v w : Nat} {D : Digits N m}
    {k : Fin m} {s q : Bool}

namespace Site

def copyNumber (hn : 0 < n) (q : Bool) (x : Local s q n) : Fin (mult s q n) := by
  cases q
  · exact major hn x.1
  · exact (0 : Fin 1)

def childNumber (hn : 0 < n) (q : Bool) (x : Local s q n) : Fin (childLength s q n) := by
  cases q
  · exact minor hn x.1
  · exact x.1

def childResidue {hd : 0 < d} {t : Fin d} (dv : d ∣ h) (q : Bool) (r : Fine hd h t) :
    Fine hd h (if q then t.rev else t) := by
  cases q
  · exact r
  · exact reverseIndex hd dv t r

def posted (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (q : Bool) (x : Local s q n) :
    Slot hd (if q then t.rev else t) (next s q n v) w (childLength s q n*h) :=
  ((receive hn ready q (x.2,copyNumber hn q x,j)).2,i,
    (monomial hd hh dv _ (childLength s q n)).undo (childResidue dv q r,childNumber hn q x))

theorem ordinary_return (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (x : Local s false n) :
    (ordinaryReturn s hn hd hh dv t w (ready false)).run (mark hn hh dv ready i j r false x) =
      posted hn hh dv ready i j r false x := by
  let b := block (width_pos hn) (ready false) j
  let a := arrange hd hh dv t n w (Nat.mul_pos (Nat.succ_pos _) hn) (ready false)
  let e := a.thenDo (toOrdinary s hn hd t h v w)
  have eq : e.run (mark hn hh dv ready i j r false x) = ((i,b),ord hn r x) := by
    have he := block_join (width_pos hn) (ready false) b x.1
    have hm := digit_join (width_pos hn) (ready false) b x.1
    simp only [e,a,mark,Iso.thenDo,arrange,splitIndex,toOrdinary,ord,Iso.right]
    exact Prod.ext (Prod.ext rfl he) (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (congrArg (major hn) hm) (congrArg (minor hn) hm))))
  change (ordinaryChild s n v w hd hh dv t).undo (e.run _) = _
  rw [eq]
  rfl

theorem exchange_return (hn : 0 < n) {hd : 0 < d} {t : Fin d}
    (hh : 0 < h) (dv : d ∣ h) (ready : Ready s n v)
    (i : Fin w) (j : Fin v) (r : Fine hd h t) (x : Local s true n) :
    (exchangeReturn s hn hd hh dv t w (ready true)).run (mark hn hh dv ready i j r true x) =
      posted hn hh dv ready i j r true x := by
  let a := arrange hd hh dv t n w (width_pos (second := s) (branch := true) hn) (ready true)
  let e := a.thenDo (toExchange s n hd dv t v w)
  let b := block (width_pos hn) (ready true) j
  have eq : e.run (mark hn hh dv ready i j r true x) = ((i,b),ex dv r x) := by
    simp [e,a,mark,b,Iso.thenDo,arrange,splitIndex,toExchange,ex,Iso.right]
    rfl
  change (exchangeChild s n v w hd hh dv t).undo (e.run _) = _
  rw [eq]
  rfl

end Site

theorem Active.released (a : Active D k) (q : Bool) (fit : a.Fits q)
    (i : Fin a.shape.w) (j : Fin a.shape.v) (r : a.site.Residue) (x : Site.Row D k q) :
    (a.returns q fit).run (a.site.localPoint i j r q x) =
      Site.posted (D.pos k) a.site.positive a.site.div a.site.ready i j r q x := by
  obtain ⟨⟨d,L,v,w,hd,t,hL,hv,hw⟩,⟨h,hh,dv,len,ready⟩⟩ := a
  change L = _ at len
  subst L
  cases q
  · exact Site.ordinary_return (D.pos k) hh dv ready i j r x
  · exact Site.exchange_return (D.pos k) hh dv ready i j r x

theorem Safe.released (c : Safe D k) (q : Bool)
    (i : Fin c.toChoice.active.shape.w) (j : Fin c.toChoice.active.shape.v)
    (r : c.toChoice.active.site.Residue) (x : Site.Row D k q) :
    c.sent i j r q x =
      Site.posted (D.pos k) c.toChoice.active.site.positive c.toChoice.active.site.div
        c.toChoice.active.site.ready i j r q x :=
  c.toChoice.active.released _ _ _ _ _ _

end ThinMatmul.ReaderResidue
