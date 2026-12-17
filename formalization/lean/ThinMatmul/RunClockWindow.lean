import ThinMatmul.RunClockSchedule
import ThinMatmul.ReaderPolicyRoomTotals

/-!
# The actual reader guard from the run policy

Construct the controller on the roots of one run. It needs no
timetable input. At every reached frame, even on a word that will
fail a later class check, the prescribed split has room. A valid
history leaves each output length exactly at the lower endpoint.
-/
namespace ThinMatmul.RunClock.Config
open Lean.Grind PackedHistory ReaderPolicy BlockVariance BlockVariance.Reader
open ReaderPolicy.DyadicBlock
open ReaderResidue (Shape)
universe u
variable {s b : Nat} {c : Counts} (a : Config)

def other (f : Frame Nat) (_ : Nat) : Bool := decide (f.batch.held = 1)

variable (K : Type u) [CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)

abbrev readers := Dual.make K b (bandList b₀ r) (by omega : 2 ≤ a.n) hr ps

noncomputable def setup : Setup (a.readers K b₀ r hn hr ps) where
  leg := 0
  batches := a.batches (itinerary b b₀ r) c
  policy := PackedLink.natural (a.policy (itinerary b b₀ r) w)
  held := held
  layout := clock _
  shift := shift (itinerary b b₀ r)
  other := other
  entry := Dual.make_entry _ _ _ _ _ _

theorem ticks_exact : (a.batches (itinerary b b₀ r) c).length = ticks b (bandList b₀ r) := by
  rw [length,ticks,dual_four,length_four]; rfl

theorem covers (size : ps.length = s)
    (v : History (a.batches (itinerary b b₀ r) c)) :
    (clock (a.readers K b₀ r hn hr ps)).Covers 0
      (PackedLink.natural (a.policy (itinerary b b₀ r) w)) v := by
  apply Dual.covers K _ _ _ _ _ _ _ _ (Nat.le_of_eq (a.ticks_exact b₀ r))
  intro j f hit i read
  have e := PackedLink.ideal_nat (a.policy (itinerary b b₀ r) w) v [] j
  change ideal _ v [] j = _ at e
  rw [e] at hit
  obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp read.2
  rw [size]
  exact i.isLt

private theorem index_bound {N : Nat} {x : Reader K N} {l : List (Reader K N)}
    (i : Cursor x l) : i.index < l.length := by
  induction i with
  | here => exact Nat.succ_pos _
  | later y i ih => exact Nat.succ_lt_succ ih

theorem guard (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z)
    {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps)) :
    let S := a.setup K b₀ r hn hr ps w held
    (∀ q (k : Fin x.m) (f : Frame Nat), S.source i k q = some f →
      S.Room i k f (S.current i q k.val)) ∧
    (∀ q v, S.Valid q v → (S.current i q x.m).L = 2^b₀) := by
  apply Setup.universal_guard _ i b b₀ r hn short _ _ rfl
    (a.covers K b₀ r hn hr ps w size)
  · intro v
    have e := index_bound K i
    rw [Dual.make_size,size] at e
    exact a.timetable _ w v ⟨i.index,e⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact fun _ => entry z hz
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
    exact (Dual.chronological _ _ hr).trans (dual_four _ _)

theorem actual_window (short : r ≤ Population.ell a.n)
    (ts : List (Fin (ReaderResidue.stride b b₀))) (size : ts.length = s)
    {x : Reader K a.n}
    (i : Cursor x (a.readers K b₀ r hn hr (entries b₀ r hn hr short ts))) :
    let S := a.setup K b₀ r hn hr (entries b₀ r hn hr short ts) w held
    (∀ q k, (S.pick i k q).isSome = (S.source i k q).isSome) ∧
    (∀ q v, S.Valid q v → (S.current i q x.m).L = 2^b₀) := by
  have g := a.guard K b₀ r hn hr _ w held short (by simp [entries,size])
    (entries_ok b₀ r hn hr short ts) i
  exact ⟨Setup.picked_iff _ i g.1,g.2⟩

end ThinMatmul.RunClock.Config
