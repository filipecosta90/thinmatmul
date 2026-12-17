import MarkReader
import WindowOpen

/-! Execute the closing permutation on the retained child. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Adaptive (cfg)
open Cut
section
variable {n d s k : ℕ} {V A W : Dots} {jobs : List Job} {F G : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    {ts : List Stamp} (T : Ticket z p) (I m : ℕ)
    (x : Board s n k (stamps n p.1 ++ ts) A) (y : Board s n k ts W)
    (sweep : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (e : Exposed z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^p.2.base)

attribute [local csimp] eq_reader grid_eq
def run_share : Fields (y 1).w × Fields (y 2).w ↪ T.fields where
  toFun q b i := Fin.cast (congrFun (T.exit_width x y sweep fresh b) i)
    (by cases b; exact q.1 i; exact q.2 i)
  inj' := by
    intro a b h
    apply Prod.ext
    · exact funext fun i => Fin.ext (by have eq := congrArg Fin.val (congrFun (congrFun h false) i); exact eq)
    · exact funext fun i => Fin.ext (by have eq := congrArg Fin.val (congrFun (congrFun h true) i); exact eq)
theorem eq_share : @share = @run_share := rfl
attribute [local csimp] eq_share

def run_enclosing : First I W G ↪ Waiting I x × p.2.Child T.code where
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
theorem eq_enclosing : @enclosing = @run_enclosing := rfl
attribute [local csimp] eq_enclosing

def run_closeWindow : First I W G ↪ Waiting I x × p.2.Local :=
  (T.enclosing I x y sweep e fresh size).trans
    ((Function.Embedding.refl _).prodMap (p.2.target T.code m))
theorem eq_closeWindow : @closeWindow = @run_closeWindow := rfl
attribute [local csimp] eq_closeWindow

end
end ThinMatmul.LiveChart.Ticket
