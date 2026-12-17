import ChainRouteWidth

/-! Adaptive axis order on the actual run clock. The numerical
guard is unchanged, since it applies to either shared coordinate. -/
namespace ThinMatmul.RunClock.Config
open Lean.Grind BlockVariance BlockVariance.Reader ReaderPolicy
open PackedHistory (History numbers execute)
open ReaderPolicy.DyadicBlock
open ReaderResidue (Shape)
universe u
variable {s b B : Nat} {c : Counts} (a : Config)
    (K : Type u) [CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (ps : List (Shape a.n)) (w : State s c) (held : Held)
    (short : r ≤ Population.ell a.n) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z)

noncomputable abbrev routed := (a.setup K b₀ r hn hr ps w held).oriented

include short size entry in
theorem routed_guard {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps)) :
    let S := a.routed K b₀ r hn hr ps w held
    (∀ q (k : Fin x.m) (f : Frame Nat), S.source i k q = some f →
      S.Room i k f (S.current i q k.val)) ∧
    (∀ q v, S.Valid q v → (S.current i q x.m).L = 2^b₀) := by
  apply Setup.universal_guard _ i b b₀ r hn short _ _ rfl
    (a.covers K b₀ r hn hr ps w size)
  · intro v
    have bound {N : Nat} {y : Reader K N} {l : List (Reader K N)}
        (j : Cursor y l) : j.index < l.length := by
      induction j with
      | here => exact Nat.succ_pos _
      | later _ _ ih => exact Nat.succ_lt_succ ih
    have e := bound i
    rw [Dual.make_size,size] at e
    exact a.timetable _ w v ⟨i.index,e⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact fun _ => entry z hz
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs K i)
    exact (Dual.chronological _ _ hr).trans (dual_four _ _)

include short entry large in
theorem adequate {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps))
    (q : Word (a.readers K b₀ r hn hr ps)) :
    a.n^92 ≤ least (x.shape (i.label q)) ∧
    0 < (x.shape (i.label q)).schedule.size ∧ x.m ≤ 4*a.n^2 := by
  refine ⟨?_,?_,Dual.window_slots b b₀ r hn hr short _ i⟩
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact large z hz
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (occurs K i)
    exact entry_pos (entry z hz) (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (large z hz))

include short entry large in
theorem routed_returned (q : Word (a.readers K b₀ r hn hr ps)) :
    Nonempty ((a.routed K b₀ r hn hr ps w held).Returned q) :=
  Setup.returned_exists _ q hn (fun i => a.adequate K b₀ r hn hr ps short entry large i q)

include short size entry large in
theorem routed_history (hb : 4 ≤ B) (p : PackedHistory.Columns)
    (v : History (a.routed K b₀ r hn hr ps w held).batches)
    (hold : held = ReaderPolicy.decode B (numbers B p v 0)) :
    let S := a.routed K b₀ r hn hr ps w held
    ∃ h : S.ReturnedHistory, h.history = v ∧ S.decision h.place = some (execute S.policy v) ∧
      ∀ {x} (i : Cursor x (a.readers K b₀ r hn hr ps)), (S.charts h.word i).now.L = 2^b₀ := by
  let S := a.routed K b₀ r hn hr ps w held
  let q := S.layout.encoded S.policy v
  have good : S.Valid q v :=
    S.valid_encoded hb p v hold (a.covers K b₀ r hn hr ps w size v)
  obtain ⟨u⟩ := a.routed_returned K b₀ r hn hr ps w held short entry large q
  refine ⟨⟨v,q,good,u⟩,rfl,S.decode_land q u v good,?_⟩
  intro x i
  change (S.snapshot i q x.m).now.L = _
  rw [S.final_shape i q]
  exact (a.routed_guard K b₀ r hn hr ps w held short size entry i).2 q v good

include short entry large in
theorem routed_limits {x : Reader K a.n} (i : Cursor x (a.readers K b₀ r hn hr ps))
    (q : Word (a.readers K b₀ r hn hr ps)) (v : History (a.routed K b₀ r hn hr ps w held).batches)
    (t : Nat) (le : t ≤ x.m) (z : Bool) :
    let y := (a.setup K b₀ r hn hr ps w held).width i q v t z
    a.n^91 ≤ y ∧ y ≤ a.n^94 := by
  have h := a.adequate K b₀ r hn hr ps short entry large i q
  exact Setup.width_limits _ i q v t z hn h.1 le (Nat.le_trans le h.2.2)

end ThinMatmul.RunClock.Config
