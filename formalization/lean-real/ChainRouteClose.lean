import Adaptive
import ChainRouteAfter
import LiveOpenWindow

/-! Place a whole returned rectangle into the passive coordinates
and the actual physical reader. The class test follows from the
returned digits, with no restriction on either shared index. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Adaptive (cfg)
open Cut
noncomputable section
variable {n d s k : ℕ} {V A W : Dots} {jobs : List Job} {F G : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    {ts : List Stamp} (T : Ticket z p) (I m : ℕ)
    (x : Board s n k (stamps n p.1 ++ ts) A) (y : Board s n k ts W)
    (sweep : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (e : Exposed z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^p.2.base)

theorem fits_back (a : First I W G) : T.Fits (grid p (e.back I G a).2.1) := by
  unfold Fits
  rw [show raw (D u p.1) p.2.ps (grid p (e.back I G a).2.1) = classes _ (e.back I G a).2.1
    from funext fun t => funext fun i => grid_flag p _ t i]
  exact e.back_good a

def share : Fields (y 1).w × Fields (y 2).w ↪ T.fields where
  toFun q b i := Fin.cast (congrFun (T.exit_width x y sweep fresh b) i)
    (by cases b; exact q.1 i; exact q.2 i)
  inj' := by
    intro a b h
    apply Prod.ext
    · exact funext fun i => Fin.ext (by have eq := congrArg Fin.val (congrFun (congrFun h false) i); exact eq)
    · exact funext fun i => Fin.ext (by have eq := congrArg Fin.val (congrFun (congrFun h true) i); exact eq)

def enclosing : First I W G ↪ Waiting I x × p.2.Child T.code where
  toFun a :=
    let q := e.back I G a
    (q.1, T.payload (grid p q.2.1) (T.fits_back I x y e a)
      (fun j => Fin.cast (size j) (q.2.2.2.2 j))
      (T.share x y sweep fresh (q.2.2.1,q.2.2.2.1)))
  inj' := by
    intro a b h
    obtain ⟨first,last⟩ := Prod.mk.inj h
    have deck := (grid p).injective (congrArg Child.word last)
    have shared := (T.share x y sweep fresh).injective (eq_of_heq (Child.mk.inj last).2.2.2)
    have mono := congrArg Child.monomial last
    apply (e.back I G).injective
    exact Prod.ext first (Prod.ext deck (Prod.ext (Prod.mk.inj shared).1
      (Prod.ext (Prod.mk.inj shared).2
        (funext fun i => Fin.ext (by have eq := congrArg Fin.val (congrFun mono i); exact eq)))))

def closeWindow : First I W G ↪ Waiting I x × p.2.Local :=
  (T.enclosing I x y sweep e fresh size).trans
    ((Function.Embedding.refl _).prodMap (p.2.target T.code m))

theorem word_closeWindow (a : First I W G) :
    (box (D u p.1) p.2.ps (T.closeWindow I m x y sweep e fresh size a).2).1 =
      grid p (e.back I G a).2.1 :=
  p.2.target_word T.code m (T.enclosing I x y sweep e fresh size a).2

theorem passive_closeWindow (a : First I W G) :
    let w := e.unpack 2 a.val.2.1
    let r := e.unpack 1 a.val.2.2.1
    (T.closeWindow I m x y sweep e fresh size a).1 =
      (a.val.1,w.1,r.1,chooseDeck z s (stamps n p.1) r.2.1 w.2.1) := rfl

theorem read_closeWindow (a : First I W G) :
    ChainRows.Prefix.Machine.Live.applyProgram (p.2.schedule T.code) (raw (D u p.1) p.2.ps
      (box (D u p.1) p.2.ps (T.closeWindow I m x y sweep e fresh size a).2).1) = some T.got := by
  rw [word_closeWindow]
  exact T.read (T.fits_back I x y e a)

end
end ThinMatmul.LiveChart.Ticket
