import ThinMatmul.RunClockTrace

/-!
# The one-family mesh and the accounting trace

Any ranked run yields the same prescribed batch list when the groups
of the accounting mesh are flattened in chronological order. Padded
batches have size zero and carry no rank information.
-/
namespace ThinMatmul.RunClock
open ThinMatmul.Dyadic (Pair Path level)
open PackedHistory ReaderPolicy.DyadicBlock
variable {s b h k : Nat} {ps : List Pair} {c : Counts}

theorem path_order (path : Path ps h k) :
    ps.Nodup ∧ ∀ p ∈ ps, h < p.before := by
  induction path with
  | nil => simp
  | @cons p ps k hv tail ih =>
    have gt : p.after < p.before := by have := (Pair.moves hv).1; have := hv.2; omega
    refine ⟨List.nodup_cons.mpr ⟨fun hp => Nat.lt_irrefl _ (ih.2 p hp),ih.1⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact gt
    · exact Nat.lt_trans gt (ih.2 _ hq)

theorem no_repeat (b b₀ r : Nat) : (itinerary b b₀ r).Nodup :=
  (List.reverse_perm _).nodup (path_order (itin_path b b₀ r)).1

variable {n M : Nat} (T : SingleRun.Trace s n M)

theorem mesh_order (u : List Nat) :
    T.group u = (u.reverse.flatMap (visitsIn (level n))).flatMap T.pair := by
  rw [List.flatMap_assoc]; rfl

theorem group_order (b₀ r : Nat) :
    T.group (List.range' b₀ r) = (itinerary (level n) b₀ r).flatMap T.pair :=
  mesh_order T _

theorem merge (l : List (List Nat)) :
    (l.reverse.map T.group).flatten = T.group l.flatten := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.reverse_cons,List.map_append,List.flatten_append,List.map_singleton,
      List.flatten_cons,List.flatten_nil,List.append_nil,ih,List.flatten_cons]
    rw [SingleRun.Trace.group,SingleRun.Trace.group,SingleRun.Trace.group,
      List.reverse_append,List.flatMap_append]

theorem full (hn : 257 ≤ n) :
    T.lists.flatten = (itinerary (level n) 0 n).flatMap T.pair := by
  rw [SingleRun.Trace.lists,merge,SingleRun.mesh,
    BlockVariance.groups_flat (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos _)),
    List.range_eq_range',group_order]

namespace Config
variable (a : Config)

def groupTrace (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n) (b₀ r : Nat)
    (w : State s c) (v : History (a.batches (itinerary (level a.n) b₀ r) c)) :=
  a.trace hn hm _ w v

theorem group_eq (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n) (b₀ r : Nat) (w : State s c)
    (v : History (a.batches (itinerary (level a.n) b₀ r) c)) :
    (a.groupTrace hn hm b₀ r w v).group (List.range' b₀ r) =
      a.batches (itinerary (level a.n) b₀ r) c := by
  rw [group_order]
  exact a.trace_eq hn hm _ (no_repeat _ _ _) w v

abbrev route := itinerary (level a.n) 0 a.n
abbrev run (s : Nat) := a.batches a.route ⟨s,0,0⟩

def runTrace (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n) (s : Nat) (v : History (a.run s)) :=
  a.groupTrace (by omega) hm 0 a.n (start s) v

theorem run_eq (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n) (s : Nat) (v : History (a.run s)) :
    (a.runTrace hn hm s v).lists.flatten = a.run s := by
  rw [full _ hn]
  exact a.trace_eq (by omega) hm _ (no_repeat _ _ _) (start s) v

end Config
end ThinMatmul.RunClock
