import Adaptive
import LiveChronology

/-! Split the history at window boundaries and update the numbered
root lists with the four actual ranks of every dyadic pair. -/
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
open PackedHistory (stream chunk)
theorem held_columns (x y : History l) (h : Fixed 0 x y) :
    numbers 4 empty x 0 = numbers 4 empty y 0 := by
  have stream_eq : stream 4 x 0 = stream 4 y 0 := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      obtain ⟨r,x⟩ := x
      obtain ⟨t,y⟩ := y
      obtain ⟨eq,h⟩ := h
      funext i
      simp only [stream,ih x y h]
      by_cases e : b.held = 0
      · rw [show t = r from eq e]
      · simp [chunk,Ne.symm e]
  funext i
  simp only [numbers,stream_eq]

def firstRanks : (bs : List Batch) → History bs
  | [] => ()
  | b::l => (⟨0,PackedHistory.bin_pos b.fit⟩,firstRanks l)

def after (a : RunClock.Config) : (ts : List Pair) → {c : Counts} →
    State s c → History (a.batches ts c) → State s (finish a c ts)
  | [],_,x,_ => x
  | p::ts,_,x,h =>
    let y := x.side (a.chooseZ p)
    let z := (y.move (a.rule p false) h.1 h.2.1).turn
    let w := (z.move (a.rule p true) h.2.2.1 h.2.2.2.1).turn
    after a ts (w.side (a.chooseZ p)) h.2.2.2.2

def batches (a : RunClock.Config) : List (Piece u F) → Counts → List Batch
  | [],_ => []
  | p::ps,c => a.batches (ticks p) c ++ batches a ps (finish a c (ticks p))

theorem batches_add (a : RunClock.Config) (ts vs : List Pair) (c : Counts) :
    a.batches (ts++vs) c = a.batches ts c ++ a.batches vs (finish a c ts) := by
  induction ts generalizing c with
  | nil => rfl
  | cons p ts ih =>
    simp only [List.cons_append,RunClock.Config.batches,RunClock.Config.visit,
      ih,finish,List.foldl_cons]

theorem batches_eq (a : RunClock.Config) (ps : List (Piece u F)) (c : Counts) :
    batches a ps c = a.batches (ps.flatMap ticks) c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih => rw [List.flatMap_cons,batches_add,batches,ih]

structure Ticket (z : Adaptive) (p : Piece u F) where
  c : Counts
  state : State s c
  ranks : History ((cfg n z).batches (ticks p) c)

namespace Ticket
variable (v : Ticket z p)
def code : Code s :=
  ⟨z,v.c,v.state,decode 4 (numbers 4 empty v.ranks 0)⟩

def reader := PackedLink.natural ((cfg n z).policy (ticks p) v.state)
def got : Payload := execute v.reader v.ranks

def Fits (x : p.2.SmallWord) :=
  Branches 0 (raw (D u p.1) p.2.ps x) v.reader v.ranks 0

theorem read {x : p.2.SmallWord} (h : v.Fits x) :
    Live.applyProgram (p.2.schedule v.code) (raw (D u p.1) p.2.ps x) = some v.got :=
  recover_packed (by decide : 4 ≤ 4) empty 0 _ v.reader v.ranks h
end Ticket

end
end ThinMatmul.LiveChart
