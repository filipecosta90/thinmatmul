import Adaptive
import LiveTickets

/-! The history recovered at a window is exactly the segment of the
plan between its two cuts. Only the earlier segments are needed to
determine its initial state. -/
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
open VectorBranch (Fixed fixed_cut cut_inj)
abbrev records (z : Adaptive) (ps : List (Piece u F)) (c : Counts) :=
  History (batches (cfg n z) ps c)

def separate (p : Piece u F) (ps : List (Piece u F)) (c : Counts) (z : Adaptive) :=
  PackedBranch.cut (batches (cfg n z) ps (finish (cfg n z) c (ticks p))) ((cfg n z).batches (ticks p) c)

def track (z : Adaptive) : (ps : List (Piece u F)) → {c : Counts} →
    State s c → records z ps c → (p : Piece u F) → Ticket z p
  | [],c,t,_,_ => ⟨c,t,firstRanks _⟩
  | p::ps,c,t,h,r =>
    let v := separate p ps c z h
    if e : p = r then e ▸ (⟨c,t,v.1⟩ : Ticket z p)
    else track z ps (after (cfg n z) (ticks p) t v.1) v.2 r

variable {t : State s c} {x y : records z ps c}

theorem first (p : Piece u F) (ps : List (Piece u F)) (t : State s c)
    (x : records z (p::ps) c) : track z (p::ps) t x p = ⟨c,t,(separate p ps c z x).1⟩ := by
  simp only [track,dite_true]

theorem rest (p : Piece u F) (ps : List (Piece u F)) (t : State s c)
    (x : records z (p::ps) c) (r : Piece u F) (ne : p ≠ r) :
    track z (p::ps) t x r =
      track z ps (after (cfg n z) (ticks p) t (separate p ps c z x).1)
        (separate p ps c z x).2 r := by
  rw [track,dite_eq_right ne]

theorem head_same {p : Piece u F} {x y : records z (p::ps) c}
    (h : (track z (p::ps) t x p).got = (track z (p::ps) t y p).got) :
    (separate p ps c z x).1 = (separate p ps c z y).1 := by
  rw [first,first] at h
  exact PackedHistory.execute_injective (PackedLink.natural ((cfg n z).policy (ticks p) t)) h

theorem track_injective (order : ps.Pairwise Before)
    (h : ∀ p ∈ ps, (track z ps t x p).got = (track z ps t y p).got) : x = y := by
  induction ps generalizing c with
  | nil => exact Subsingleton.elim (α:=Unit) x y
  | cons p ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    have eq := head_same (h p List.mem_cons_self)
    apply cut_inj (l:=(cfg n z).batches (ticks p) c)
      (r:=batches (cfg n z) ps (finish (cfg n z) c (ticks p)))
    refine Prod.ext eq (ih (x:=(separate p ps c z x).2) (y:=(separate p ps c z y).2)
      (t:=after (cfg n z) (ticks p) t (separate p ps c z y).1) tail ?_)
    intro r hr
    have ne : p ≠ r := by rintro rfl; exact (Nat.lt_irrefl _) (head p hr).2
    have a := h r (List.mem_cons_of_mem _ hr)
    rw [rest _ _ _ _ _ ne,rest _ _ _ _ _ ne,eq] at a
    exact a

theorem track_prior (order : ps.Pairwise Before) (same : Fixed 0 x y)
    (hp : p ∈ ps) (h : ∀ r ∈ ps, Before r p →
      (track z ps t x r).got = (track z ps t y r).got) :
    (track z ps t x p).code = (track z ps t y p).code := by
  induction ps generalizing c with
  | nil => simp at hp
  | cons r ps ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp order
    have fixed := fixed_cut (l:=(cfg n z).batches (ticks r) c)
      (r:=batches (cfg n z) ps (finish (cfg n z) c (ticks r))) x y same
    rcases List.mem_cons.mp hp with rfl|hp
    · rw [first,first]
      have eq := held_columns _ _ fixed.1
      simp only [Ticket.code,separate,eq]
    · have eq := head_same (h r List.mem_cons_self (head p hp))
      have ne : r ≠ p := by rintro rfl; exact (Nat.lt_irrefl _) (head r hp).2
      rw [rest _ _ _ _ _ ne,rest _ _ _ _ _ ne,eq]
      refine ih tail fixed.2 hp ?_
      intro a ha prior
      have ne : r ≠ a := by rintro rfl; exact (Nat.lt_irrefl _) (head r ha).2
      have c' := h a (List.mem_cons_of_mem _ ha) prior
      rw [rest _ _ _ _ _ ne,rest _ _ _ _ _ ne,eq] at c'
      exact c'
end
end ThinMatmul.LiveChart
