import Adaptive
import LiveJournal
import LiveExit

/-! Build the complete branch log of a marked plan. To verify the
readback it now suffices to give the active digit classes of each
window. No uniqueness or cross-history collision test remains. -/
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
open VectorBranch (Fixed)
variable {j : History (jobs.map Job.batch)}

structure Book (z : Adaptive) (o : Cut.Order u F) where
  order : o.seq.reverse.Pairwise Before
  c : Counts
  state : State s c
  batches_eq : batches (cfg n z) o.seq.reverse c = jobs.map Job.batch

theorem book (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    ∃ o : Cut.Order u F, Nonempty (Book z o) := by
  obtain ⟨o,h⟩ := chronological mark
  obtain ⟨_,_,_,_,_,c,t,e,_⟩ := mark.policy
  exact ⟨o,⟨h,c,t,by rw [batches_eq,total]; exact e⟩⟩

namespace Book
variable (B : Book z o)
def convert {l l' : List Batch} (e : l = l') : History l' ≃ History l := by
  cases e
  exact Equiv.refl _

theorem fixed {l l' : List Batch} (e : l = l') {x y : History l'} (h : Fixed 0 x y) :
    Fixed 0 (convert e x) (convert e y) := by cases e; exact h

theorem fixed_both {l : List Batch} {x y j : History l} (h : Fixed 0 j x) (g : Fixed 0 j y) :
    Fixed 0 x y := by
  induction l with
  | nil => trivial
  | cons b l ih => exact ⟨fun e => (g.1 e).trans (h.1 e).symm,ih h.2 g.2⟩

def ticket (p : Piece u F) (x : Selected 0 j) :=
  track z o.seq.reverse B.state (convert B.batches_eq x.val) p

def log (j : History (jobs.map Job.batch)) : Log o j where
  code p x := (B.ticket p x).code
  got p x := (B.ticket p x).got
  prior _p hp x y h :=
    track_prior B.order (fixed _ (fixed_both x.property y.property)) (List.mem_reverse.mpr hp)
      (fun r hr hrp => h r (List.mem_reverse.mp hr) hrp.1 hrp.2)
  unique _x _y h := Subtype.ext ((convert B.batches_eq).injective
    (track_injective B.order (fun p hp => h p (List.mem_reverse.mp hp))))

def Fits (w : Selected 0 j) (x : BlockVariance.Tuple u.word) :=
  ∀ p ∈ o.seq, (B.ticket p w).Fits (p.2.join.symm x).2

theorem reads {w : Selected 0 j} {x : BlockVariance.Tuple u.word} (h : B.Fits w x) :
    (B.log j).Reads w x := fun p hp => (B.ticket p w).read (h p hp)

variable {f : Layout u I F}
def place (f : Layout u I F)
    (put : ∀ j, Selected 0 j → End u I G ↪ First I u.kept F)
    (fits : ∀ j w y, B.Fits w (f.symm (put j w y)).1)
    (chart : ∀ (p : Piece u F) (_ : History (jobs.map Job.batch)), p.2.Axis f)
    (order : ∀ p j, (chart p j).pair = p.2.join) : Placement o f G :=
  ⟨B.log,put,fun j w y => B.reads (fits j w y),chart,order⟩

end Book
end
end ThinMatmul.LiveChart
