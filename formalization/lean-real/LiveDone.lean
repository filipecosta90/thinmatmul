import Adaptive
import LiveRow

/-! Record the ranks in order without any transports along equalities
of batch lists. A successful run recovers the original typed history. -/
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}

open PackedBranch.Parallel (Flow)
open LiveCap.Inventory (Board Mapped baseWidths)
variable {W : Dots} {b : ℕ}

open VectorBranch (Fixed fixed_cut)
open LiveCap.Inventory (Waiting Exposed)
open Front (Position Exits)
open Front.Position (enter advance entered spectator)
variable {f : Layout u I F} {B : Book z o} {j : History (jobs.map Job.batch)}
  {lo : ℕ}

namespace Front
variable {A : Type}

open ReaderPolicy.Shared (ranks)

theorem ranks_inj {l : List Batch} : Function.Injective (@ranks l) := by
  induction l with
  | nil => exact fun x y _ => Subsingleton.elim (α:=Unit) x y
  | cons b l ih =>
    intro x y h
    obtain ⟨a,r⟩ := x
    obtain ⟨b,t⟩ := y
    simp only [ranks,List.cons.injEq] at h
    exact Prod.ext (Fin.ext h.1) (ih h.2)

theorem ranks_cut {l r : List Batch} (x : History (l++r)) :
    ranks x = ranks (PackedBranch.cut r l x).1 ++ ranks (PackedBranch.cut r l x).2 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨k,x⟩ := x
    exact congrArg (List.cons k.val) (ih x)

theorem ranks_convert {l r : List Batch} (e : l = r) (x : History r) :
    ranks (Book.convert e x) = ranks x := by
  subst r; rfl

abbrev Actions (f : Layout u I F) := ∀ p : Piece u F, p.2.Pass f

def output (m : ℕ) (hI : 0 < I) (ps : List (Piece u F)) (a : Actions f)
    (x : First I u.kept F) :=
  Reset.original (ps.reverse.map (fun p => ((a p).run m hI).reset)) (delta x)

theorem output_step (m : ℕ) (hI : 0 < I) (p : Piece u F) (ps : List (Piece u F))
    (a : Actions f) (x : First I u.kept F) :
    output m hI (p::ps) a x = ((a p).run m hI).reset.action (output m hI ps a x) := by
  have compose (l : List (Reset (E m) n s (grade f))) (w : Reset (E m) n s (grade f))
      (v : First I u.kept F → E m) :
      Reset.original (l++[w]) v = w.action (Reset.original l v) := by
    induction l generalizing v with
    | nil => rfl
    | cons b l ih => exact ih (b.action v)
  simp only [output,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,compose]

namespace Row
variable (R : Row hm W G f B j ps c b)
def Done (hI : 0 < I) (a : Actions f) (put : Selected 0 j → First I W G ↪ First I u.kept F) :=
  ∀ (w : Selected 0 j) (y : First I W G),
    B.Fits w (f.symm (put w y)).1 ∧ ∃ v, ranks v = ranks (R.data w) ∧
      (R.node (R.key w)).flow.Simulates I v y.val (address (R.atRow (R.key w)).put)
        (scalar hm (output m hI ps a (put w y)))

end Row
end Front
end
end ThinMatmul.LiveChart
