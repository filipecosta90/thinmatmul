import ThinMatmul.ReaderPolicyRoomIdeal

/-!
# Feasibility for every input, including invalid class counts

The policy conditions below involve only complete ranked histories.
They imply that a reached split always passes the numeric guard, and
that a valid history finishes with the prescribed outgoing length.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory
open ReaderResidue (Shape)
open DyadicBlock (bandList itinerary Entry four clock)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

namespace Setup
variable (s : Setup l) (i : Cursor a l)

theorem universal_guard (b b₀ r : Nat) (hn : 4 ≤ N) (short : r ≤ Population.ell N)
    (entry : ∀ x, Entry b b₀ r (a.shape x))
    (digits : a.D.moves = (itinerary b b₀ r).flatMap four)
    (timed : s.layout = clock l)
    (cover : ∀ w, s.layout.Covers s.leg s.policy w)
    (law : ∀ w, Timetable s.leg s.policy w i.index s.shift (itinerary b b₀ r)) :
    (∀ q (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
      s.Room i k f (s.current i q k.val)) ∧
    (∀ q w, s.Valid q w → (s.current i q a.m).L = 2^b₀) := by
  have len : 4*(itinerary b b₀ r).length ≤ a.m := by
    have h := congrArg List.length digits
    rw [DyadicBlock.by_index,List.length_ofFn,DyadicBlock.length_four] at h
    exact Nat.le_of_eq h.symm
  constructor
  · intro q
    apply s.room_of_replay i q cover
    intro w
    have valid := s.replay_valid w (cover w)
    have ok := (s.replay w).follows_timetable i (s.word w) w valid timed _ len (law w)
    exact ((s.replay w).window_guard i (s.word w) b b₀ r hn short (entry _) digits ok).1
  · intro q w v
    have ok := s.follows_timetable i q w v timed _ len (law w)
    exact (s.window_guard i q b b₀ r hn short (entry _) digits ok).2

/-- No reached split falls back to an idle map on a failed test.
After a failed test no further splits are reached. -/
theorem picked_iff (room : ∀ q (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
    s.Room i k f (s.current i q k.val)) (q : Word l) (k : Fin a.m) :
    (s.pick i k q).isSome = (s.source i k q).isSome := by
  cases e : s.source i k q with
  | none => simp [pick,test,e]
  | some f => rw [s.live i k q f e (room q k f e)]; rfl

end Setup

namespace DyadicBlock.Dual

theorem all_words (d b b₀ r : Nat) (hn : 4 ≤ N) (hr : 2^b ≤ N)
    (short : r ≤ Population.ell N) (ps : List (Shape N)) (len : ps.length = 2*d)
    (entry : ∀ z ∈ ps, Entry b b₀ r z)
    (s : Setup (make K b (bandList b₀ r) (by omega) hr ps))
    (timed : s.layout = clock _)
    (clocked : s.batches.length ≤ ticks b (bandList b₀ r))
    (bound : ∀ w t f, ideal s.policy w [] t = some f → ∀ z, f.reads s.leg z →
      z < 2*d)
    (i : Cursor a (make K b (bandList b₀ r) (by omega) hr ps))
    (law : ∀ w, Timetable s.leg s.policy w i.index s.shift (itinerary b b₀ r)) :
    (∀ q (k : Fin a.m) (f : Frame Nat), s.source i k q = some f →
      s.Room i k f (s.current i q k.val)) ∧
    (∀ q w, s.Valid q w → (s.current i q a.m).L = 2^b₀) := by
  refine s.universal_guard i b b₀ r hn short ?_ ?_ timed ?_ law
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact fun _ => entry z hz
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
    exact (chronological _ _ hr).trans (dual_four _ _)
  · intro w
    rw [timed]
    apply covers K b (bandList b₀ r) (by omega) hr ps s.leg s.policy w clocked
    rw [len]; exact bound w

end DyadicBlock.Dual
end ThinMatmul.ReaderPolicy
