import TiltFactoryTurns

/-! Recover the actual groups from the sequential stream. The cuts
are computed without any symbolic trace or policy. Each visited key
has four batches, also when a batch has size zero. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open ThinMatmul.Dyadic (Pair band visits stride schedule level)
open RunClock (Config Counts)
open ReaderPolicy.DyadicBlock (visitsIn)
open SingleRun (mesh Lists)
open PackedHistory (History)
variable {n j M s d : ℕ}

theorem log_length {c : Counts} (a : Config) (ps : List Pair) (w : RunClock.State s c)
    (v : History (a.batches ps c)) (q : Pair) (h : q ∈ ps) (y : Bool) :
    (a.logs ps w v q y).batches.length = 2 := by
  induction ps generalizing c with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨i,j,r,t,v⟩ := v
    rw [Config.logs]
    split
    · cases y <;> rfl
    · next ne => exact ih _ v (List.mem_cons.mp h |>.resolve_left ne)

def lengths (n : ℕ) := (mesh n).reverse.map fun l =>
  (l.map (fun k => 4*visits k (level n))).sum

theorem on_band (hn : 257 ≤ n) (l : List ℕ) (hl : l ∈ mesh n) (q : Pair)
    (h : q ∈ l.reverse.flatMap (visitsIn (level n))) :
    q ∈ ReaderPolicy.DyadicBlock.itinerary (level n) 0 n := by
  have w := BlockVariance.groups_flat
    (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos n)) n (level n)
  change (mesh n).flatten = List.range n at w
  obtain ⟨k,hk,z⟩ := List.mem_flatMap.mp h
  have e : k ∈ List.range n := w ▸ List.mem_flatten.mpr ⟨l,hl,List.mem_reverse.mp hk⟩
  apply List.mem_flatMap.mpr
  exact ⟨k,List.mem_reverse.mpr (List.range_eq_range' ▸ e),z⟩

theorem run_lengths (a : Config) (hn : 257 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (s : ℕ) (v : History (a.run s)) :
    (a.runTrace hn hm s v).lists.map List.length = lengths a.n := by
  let T := a.runTrace hn hm s v
  rw [SingleRun.Trace.lists,List.map_map,lengths]
  apply List.map_congr_left
  intro l hl
  dsimp only [Function.comp_apply]
  rw [RunClock.mesh_order,List.length_flatMap]
  have eq : ((l.reverse.flatMap (visitsIn (level a.n))).map (fun p => (T.pair p).length)) =
      (l.reverse.flatMap (visitsIn (level a.n))).map (fun _ => 4) := by
    apply List.map_congr_left
    intro q hq
    have mem := on_band hn l (List.mem_reverse.mp hl) q hq
    change (T.pair q).length = 4
    rw [SingleRun.Trace.pair,List.length_append]
    exact congrArg₂ (· + ·) (log_length a a.route (RunClock.start s) v q mem false)
      (log_length a a.route (RunClock.start s) v q mem true)
  rw [eq,List.map_const',List.sum_replicate_nat,List.length_flatMap]
  simp only [visitsIn,List.length_reverse,Dyadic.band_length,
    List.map_reverse,List.sum_reverse]
  clear eq hl
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul,ih,Nat.mul_comm]

def grouped : List ℕ → List PackedHistory.Batch → Lists
  | [],_ => []
  | k::ks,l => l.take k :: grouped ks (l.drop k)

theorem grouped_eq (p : Lists) : grouped (p.map List.length) p.flatten = p := by
  induction p with
  | nil => rfl
  | cons l ps ih =>
    rw [List.map_cons,List.flatten_cons,grouped,List.take_left,List.drop_left,ih]

theorem replay_groups (hn : 513 ≤ n) (hm : M^2 ≤ n) (j s : ℕ) :
    let z := IntegerChoice.policy j n n M
    let a := Adaptive.cfg n z
    grouped (lengths n) (replay n j M s).1 = (a.runTrace (by change 257 ≤ n;omega)
      (z.hm n) s (firstRanks (a.run s))).lists := by
  intro z a
  have ge : 257 ≤ a.n := by change 257 ≤ n;omega
  have e := run_lengths a ge (z.hm n) s (firstRanks (a.run s))
  change _ = lengths n at e
  rw [←e,replay_eq hn hm]
  exact grouped_eq _

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
