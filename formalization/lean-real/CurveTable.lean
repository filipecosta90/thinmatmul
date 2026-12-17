import CurvePrefix
import CurveMoves
import RunReceipts
import StraightTicket

/-! Index the two actual jobs by their unique dyadic step.
Chronological intervals are contiguous portions of the reverse mesh. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open RunClock (Counts)
open ThinMatmul.Dyadic (Pair frac level)
open Population (ell r)
open PackedHistory (Batch)
open RealScores (logarithm)
noncomputable section
variable {w : Choice} {ps u v : List Pair} {n d s : ℕ} {q : Pair}

def suffix (n : ℕ) (q : Pair) := ((pairs n).dropWhile (fun p => decide (p ≠ q))).tail

theorem suffix_eq (h : u ++ q :: v = pairs n) : suffix n q = v := by
  have nd := RunClock.no_repeat (level n) 0 n
  rw [SharpGains.itinerary_eq,List.nodup_reverse] at nd
  change (pairs n).Nodup at nd
  rw [←h] at nd
  unfold suffix
  rw [←h]
  clear h
  induction u with
  | nil => simp
  | cons p u ih =>
    obtain ⟨ne,good⟩ := List.nodup_cons.mp nd
    have a : p ≠ q := by rintro rfl; simp at ne
    rw [List.cons_append,List.dropWhile_cons]
    simpa [a] using ih good

structure Table (s n : ℕ) where
  choose : Choice

namespace Table
variable (T : Table s n)

def atMove (q : Pair) := counts T.choose s (suffix n q)
def pair (q : Pair) := split q (T.choose q) (T.atMove q)
def tag (q : Pair) := tags q (T.choose q) (T.atMove q)
def line (u : List Pair) := u.reverse.flatMap T.tag
def charge (j : Leg) (q : Pair) := frac ℝ q * load (T.choose q) (T.atMove q) j
def due (j : Leg) (u : List Pair) := (u.map (T.charge j)).sum

theorem size : all (T.atMove q) = s := total _ _ _

theorem bound {b : Batch} (h : b ∈ T.pair q) :
    b.s ≤ s ∧ b.k = b.s/q.u := by
  have e := split_stats (T.choose q) (T.atMove q) h
  rw [T.size] at e
  exact e

theorem pair_length (_hq : q.Valid) : (T.pair q).length ≤ 6 := by simp [pair,split]

theorem script_eq (h : u++v=pairs n) : T.line v = script T.choose s v := by
  induction v generalizing u with
  | nil => rfl
  | cons q v ih =>
    have h' : (u++[q])++v=pairs n := by simp [h]
    rw [line,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,script,
      ←ih h',tag,atMove,suffix_eq h]
    rfl

theorem charge_eq (i : Leg) (h : ps++u++v=pairs n) :
    score T.choose s i (u++v) = score T.choose s i v + T.due i u := by
  induction u generalizing ps with
  | nil => simp [due]
  | cons q u ih =>
    have h' : ps ++ q :: (u++v)=pairs n := by simpa using h
    have e := ih (ps:=ps++[q]) (by simpa using h)
    rw [List.cons_append,score,e,due,due,List.map_cons,List.sum_cons,charge,atMove,suffix_eq h']
    ring

def bandPairs := SingleRun.Trace.bandPairs
def interval (j : ℕ) := ((bandPairs n j).reverse).flatMap T.pair
def group (u : List ℕ) := u.reverse.flatMap T.interval
def lists := (SingleRun.mesh n).reverse.map T.group
def part (n : ℕ) (bands : List ℕ) := bands.flatMap (bandPairs n)

theorem batches (u : List ℕ) : (T.line (part n u)).map Prod.fst = T.group u := by
  simp only [line,part,List.reverse_flatMap,List.map_flatMap,
    List.flatMap_assoc,tag,tags,List.map_map,Function.comp_def]
  rfl

end Table

theorem table_flat (hn : 257 ≤ n) :
    (SingleRun.mesh n).flatMap (Table.part n) = pairs n := by
  have e := BlockVariance.groups_flat
    (Nat.mul_pos (Population.mesh_size hn).1 (Population.ell_pos n)) n (level n)
  change (SingleRun.mesh n).flatten = _ at e
  unfold Table.part
  have flat (l : List (List ℕ)) : l.flatMap (fun u => u.flatMap (Table.bandPairs n)) = l.flatten.flatMap (Table.bandPairs n) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.flatMap_cons,List.flatten_cons,List.flatMap_append,ih]
  rw [flat,e]
  clear flat hn e
  unfold Table.bandPairs SingleRun.Trace.bandPairs
  unfold pairs
  generalize level n = l
  change (List.range n).flatMap (fun j => Dyadic.band (Dyadic.visits j l)
    (Dyadic.stride j l) (Dyadic.visits j l)) = Dyadic.schedule l n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,Dyadic.schedule]

end
end ThinMatmul.Aspect.Splits
