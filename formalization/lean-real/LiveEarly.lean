import Adaptive
import LiveLocation
import LiveBridge
import LiveTurn
import LiveBeginPosition

/-! The instructions of a window are determined before its own
digits are read. This applies to every row, even if no full reading
will ever choose that row at the end of the block. -/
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

namespace Book
variable (B : Book z o) {v w : Selected 0 j} {x y : Tuple u.word}

def Past (p : Piece u F) (w : Selected 0 j) (x : Tuple u.word) :=
  ∀ r ∈ o.seq, Before r p → (B.ticket r w).Fits (r.2.join.symm x).2

theorem earlier_equal (hx : B.Past p v x) (hy : B.Past p w y)
    (eq : Log.prev p x = Log.prev p y) :
    ∀ r ∈ o.seq, Before r p → (B.ticket r v).got = (B.ticket r w).got := by
  rw [Log.prev_eq,Log.prev_eq] at eq
  intro r hr
  induction r using WellFounded.induction
    (measure (fun r : Piece u F => r.2.post.length)).wf with
  | h r ih =>
    intro before
    have code : (B.ticket r v).code = (B.ticket r w).code :=
      (B.log j).prior r hr v w (by
        intro a ha st lt
        exact ih a lt ha ⟨before.1.trans ((Nat.le_add_right _ _).trans st),lt.trans before.2⟩)
    have e := congrArg (List.drop (r.2.start-p.2.stop)) eq
    rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le before.1] at e
    have fst := (B.ticket r v).read (hx r hr before)
    rw [code,(r.2.same_suffix e).1,(B.ticket r w).read (hy r hr before)] at fst
    exact (Option.some.inj fst).symm

def issued (j : History (jobs.map Job.batch)) (p : Piece u F) (b : List Entry) :=
  if h : ∃ v : Selected 0 j, ∃ x, B.Past p v x ∧ Log.prev p x = b
  then (B.ticket p h.choose).code else (B.log j).choose p b

theorem issued_at (hp : p ∈ o.seq) (hx : B.Past p v x) :
    B.issued j p (Log.prev p x) = (B.ticket p v).code := by
  have e : ∃ w : Selected 0 j, ∃ y, B.Past p w y ∧ Log.prev p y = Log.prev p x :=
    ⟨v,x,hx,rfl⟩
  rw [issued,dite_eq_left e]
  obtain ⟨y,hy,he⟩ := e.choose_spec
  exact (B.log j).prior p hp e.choose v (fun r hr st lt => B.earlier_equal hy hx he r hr ⟨st,lt⟩)

end Book

def Front.Back (B : Book z o) (w : Selected 0 j) (x : Tuple u.word)
    (todo : List (Piece u F)) := ∀ r ∈ o.seq, r ∉ todo → (B.ticket r w).Fits (r.2.join.symm x).2

end
end ThinMatmul.LiveChart
