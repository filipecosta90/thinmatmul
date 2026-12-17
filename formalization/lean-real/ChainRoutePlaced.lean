import ChainRouteLive
import ThinMatmul.ReaderPolicyRoomJoint

/-! Actual placements in a run clock. Only the bits inspected by
the history and its held rank are constrained. -/
namespace ThinMatmul
open Lean.Grind BlockVariance BlockVariance.Reader ReaderPolicy ReaderResidue
open PackedHistory (History numbers execute)
universe u
variable {K : Type u} [CommRing K] {N B : Nat} {l : List (Reader K N)}

namespace ReaderPolicy.Setup

structure ReturnedHistory (s : Setup l) where
  history : History s.batches
  word : Word l
  valid : s.Valid word history
  point : s.Returned word

namespace ReturnedHistory
variable {s : Setup l} (h : s.ReturnedHistory)

def place : Space l := s.land h.word h.point

theorem readback : s.decision h.place = some (execute s.policy h.history) :=
  s.decode_land h.word h.point h.history h.valid

theorem injective (h' : s.ReturnedHistory) (e : h.place = h'.place) : h = h' := by
  have eq := h.readback.symm.trans ((congrArg s.decision e).trans h'.readback)
  have v : h.history = h'.history := PackedHistory.execute_injective s.policy (Option.some.inj eq)
  have r := s.land_inj ⟨h.word,h.point⟩ ⟨h'.word,h'.point⟩ e
  cases h
  cases h'
  cases v
  cases r
  rfl

end ReturnedHistory

theorem returned_exists (s : Setup l) (q : Word l) (hn : 4 ≤ N)
    (entry : ∀ {a} (i : Cursor a l), N^92 ≤ least (a.shape (i.label q)) ∧
      0 < (a.shape (i.label q)).schedule.size ∧ a.m ≤ 4*N^2) : Nonempty (s.Returned q) := by
  classical
  have point : ∀ {a} (i : Cursor a l), Nonempty ((s.charts q i).now.Point) := by
    intro a i
    obtain ⟨initial,pos,few⟩ := entry i
    have h := s.relative_loss i q hn initial few pos
    have le := Nat.le_mul_of_pos_left (s.snapshot i q a.m).remainders.length
      (Nat.pow_pos (by omega : 0 < N) (n:=80))
    have sum := (s.snapshot i q a.m).remainder_count
    have p : 0 < (s.charts q i).now.schedule.size := by
      change 0 < (s.snapshot i q a.m).now.schedule.size
      omega
    exact ⟨(s.charts q i).now.schedule.entries[0]'p⟩
  exact ⟨Charts.assemble q (s.charts q) (fun i => Classical.choice (point i))⟩

end ReaderPolicy.Setup

namespace RunClock.Config
open ReaderPolicy.DyadicBlock
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type u) [CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)
    (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z)

include short entry large in
theorem returned (q : Word (a.readers K b₀ r hn hr ps)) :
    Nonempty ((a.setup K b₀ r hn hr ps w held).Returned q) := by
  apply Setup.returned_exists _ _ hn
  intro x i
  refine ⟨?_,?_,Dual.window_slots b b₀ r hn hr short _ i⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact large z hz
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact entry_pos (entry z hz) (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (large z hz))

include short size entry large in
theorem returned_history (hb : 4 ≤ B) (p : PackedHistory.Columns)
    (v : History (a.setup K b₀ r hn hr ps w held).batches)
    (hold : held = ReaderPolicy.decode B (numbers B p v 0)) :
    let S := a.setup K b₀ r hn hr ps w held
    ∃ h : S.ReturnedHistory, h.history = v ∧ S.decision h.place = some (execute S.policy v) ∧
      ∀ {x} (i : Cursor x (a.readers K b₀ r hn hr ps)), (S.charts h.word i).now.L = 2^b₀ := by
  let S := a.setup K b₀ r hn hr ps w held
  let q := S.layout.encoded S.policy v
  have good : S.Valid q v :=
    S.valid_encoded hb p v hold (a.covers K b₀ r hn hr ps w size v)
  obtain ⟨u⟩ := a.returned K b₀ r hn hr ps w held short entry large q
  refine ⟨⟨v,q,good,u⟩,rfl,S.decode_land q u v good,?_⟩
  intro x i
  change (S.snapshot i q x.m).now.L = _
  rw [S.final_shape i q]
  exact (a.guard K b₀ r hn hr ps w held short size entry i).2 q v good

end RunClock.Config
end ThinMatmul
