import Adaptive
import LiveSpool

/-! The order and the total length leave no holes. Every window
starts at the sum of the lengths of the following windows, since
we apply the product from its last factor. -/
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

variable {k : ℕ}
def Within (ps : List (Piece u F)) (k : ℕ) := ∀ p ∈ ps, p.2.stop ≤ k

theorem within (o : Cut.Order u F) : Within o.seq.reverse u.word.length := by
  intro p _
  rw [LiveCap.Site.word,p.2.split]
  simp [Cut.stop,Cut.start,Cut.before,Cut.inside,Cut.moves,BlockVariance.blockMoves,
    List.flatMap_append]

theorem earlier_than (h : (p::ps).Pairwise Before) : Within ps p.2.start :=
  fun _ hr => ((List.pairwise_cons.mp h).1 _ hr).1

theorem amount (h : ps.Pairwise Before) (h' : Within ps k) : (strip ps).length ≤ k := by
  induction ps generalizing k with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    rw [strip_cons,List.length_append]
    exact le_trans (Nat.add_le_add_right (ih (List.pairwise_cons.mp h).2 (earlier_than h)) _)
      (h' p List.mem_cons_self)

theorem position (h : (p::ps).Pairwise Before) (h' : Within (p::ps) k)
    (full : (strip (p::ps)).length = k) : (strip ps).length = p.2.start := by
  have small := h' p List.mem_cons_self
  rw [Cut.stop] at small
  rw [strip_cons,List.length_append] at full
  have := amount (List.pairwise_cons.mp h).2 (earlier_than h)
  omega

def extract (p : Piece u F) (l : List Entry) :=
  (l.drop p.2.start).take (Cut.inside u p.1).length

theorem chunk (x : Tuple u.word) (p : Piece u F) :
    extract p (serial u.word x) = serial _ (p.2.localOrder (p.2.join.symm x).2) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := p.2.join.surjective x
  rw [extract,p.2.tail,Equiv.symm_apply_apply,← serial_size _ (p.2.localOrder b),
    List.take_left]

theorem extract_append (p : Piece u F) (a b : List Entry) (h : p.2.stop ≤ a.length) :
    extract p (a++b) = extract p a := by
  unfold extract
  rw [List.drop_append_of_le_length (by unfold Cut.stop at h; omega)]
  apply List.take_append_of_le_length
  rw [List.length_drop]
  unfold Cut.stop at h
  omega

theorem segment (h : ps.Pairwise Before) (h' : Within ps k)
    (full : (strip ps).length = k) (w : Deck s (flat ps)) (hp : p ∈ ps) :
    ∃ a, localize ps w p = some a ∧
      extract p (serial _ (spool ps w)) = serial _ (p.2.localOrder (grid p a)) := by
  induction ps generalizing k with
  | nil => simp at hp
  | cons r ps ih =>
    have pos := position h h' full
    let d := peel s (flat ps) (stamps n r.1) w
    rcases List.mem_cons.mp hp with rfl|hp
    · refine ⟨d.1,by simp [localize,d],?_⟩
      rw [spool_cons,extract,← pos,← serial_size _ (spool ps d.2),List.drop_left,
        ← serial_size _ (p.2.localOrder (grid p d.1)),List.take_length]
    · have before := (List.pairwise_cons.mp h).1 p hp
      have ne : r ≠ p := by rintro rfl; exact (Nat.lt_irrefl _) before.2
      obtain ⟨b,e,l⟩ := ih (List.pairwise_cons.mp h).2 (earlier_than h) pos d.2 hp
      refine ⟨b,by rw [localize,dite_eq_right ne]; exact e,?_⟩
      rw [spool_cons,extract_append _ _ _ (by rw [serial_size,pos]; exact before.1)]
      exact l

theorem ribbon_at (B : Book z o) (w : Deck s (stamps n u.chunk)) (hp : p ∈ o.seq) :
    let v := Equiv.cast (congrArg (Deck s) (list_flat o).symm) w
    localize o.seq.reverse v p = some ((grid p).symm (p.2.join.symm (ribbon o w)).2) := by
  let v := Equiv.cast (congrArg (Deck s) (list_flat o).symm) w
  obtain ⟨a,e,g⟩ := segment B.order (within o) (by rw [list_strip]) v (List.mem_reverse.mpr hp)
  have l := chunk (ribbon o w) p
  rw [show serial _ (ribbon o w) = serial _ (spool o.seq.reverse v) from
    (castOrder (list_strip o)).list _,g] at l
  have eq := p.2.localOrder.injective (serial_inj _ l)
  rw [← eq,Equiv.symm_apply_apply]
  exact e

end
end ThinMatmul.LiveChart
