import ThinMatmul.WindowScheduledProof

/-!
# The concrete windows of a dyadic block

The number of batches in an interval is variable. Cut by the
prescribed number of intervals and use their actual durations.
Zero-length intervals and a short final window are allowed.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Reader
universe u
variable {K : Type u} [CommRing K] {N k : Nat} {l : List (Reader K N)}

def windowAt : List Nat → Nat → Nat
  | [], _ => 0
  | t::ts, i => if i < t then 0 else windowAt ts (i-t) + 1

theorem window_mono (ts : List Nat) (x y : Nat) (le : x ≤ y) :
    windowAt ts x ≤ windowAt ts y := by
  induction ts generalizing x y with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [windowAt,windowAt]
    split
    · exact Nat.zero_le _
    · rw [ite_eq_right (by omega : ¬y < t)]
      exact Nat.succ_le_succ (ih _ _ (by omega))

theorem window_lt (ts : List Nat) (x : Nat) (fit : x < ts.sum) :
    windowAt ts x < ts.length := by
  induction ts generalizing x with
  | nil => simp at fit
  | cons t ts ih =>
    rw [windowAt,List.length_cons]
    rw [List.sum_cons] at fit
    split
    · omega
    · exact Nat.succ_lt_succ (ih _ (by omega))

theorem window_at (a b : List Nat) (t i : Nat) (hi : i < t) :
    windowAt (a ++ t::b) (a.sum+i) = a.length := by
  induction a with
  | nil => simp [windowAt,hi]
  | cons u a ih =>
    rw [List.cons_append,List.sum_cons,windowAt,ite_eq_right (by omega : ¬u+a.sum+i < u),
      show u+a.sum+i-u = a.sum+i by omega,ih,List.length_cons]

def duration (f : Nat → Nat) (bands : List Nat) := (bands.map f).sum

theorem sum_lengths (f : Nat → Nat) (gs : List (List Nat)) :
    (gs.map (duration f)).sum = duration f gs.flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.flatten_cons]
    simp [duration,List.sum_append]

def Reader.Control.divide (c : Control l) (hk : 0 < k)
    (bands : List Nat) (f : Nat → Nat) (ok : ∀ e, c.time e < duration f bands) : c.Cuts where
  count := (parts k bands).length
  window := windowAt ((parts k bands).map (duration f))
  mono := window_mono _
  fit e := by
    have fit := ok e
    have total : ((parts k bands).map (duration f)).sum = duration f bands := by
      rw [sum_lengths,parts_flat hk]
    have h := window_lt _ (c.time e) (by rw [total]; exact fit)
    simpa only [List.length_map] using h

def windowCounts (k : Nat) (blocks : List (List Nat)) :=
  blocks.map fun bs => (parts k bs).length

theorem windowCounts_sum (k : Nat) (blocks : List (List Nat)) :
    (windowCounts k blocks).sum = (refineParts k blocks).length := by
  simp [windowCounts,refineParts,List.length_flatMap]

def allCounts (n : Nat) :=
  let k := Population.ell n
  let bs := splitBlocks n (Dyadic.level n) (sigma n) k
  (List.replicate 3 (windowCounts k bs)).flatten

theorem totals (n : Nat) :
    let k := Population.ell n
    let b := Dyadic.level n
    (allCounts n).length = 3*(splitBlocks n b (sigma n) k).length ∧
    (allCounts n).sum = 3*(windows n b (sigma n) k).length := by
  dsimp only [allCounts]
  constructor
  · rw [List.length_flatten,List.map_replicate,List.sum_replicate_nat,windowCounts,List.length_map]
  · have sumEq (gs : List (List Nat)) : gs.flatten.sum = (gs.map List.sum).sum := by
      induction gs with
      | nil => rfl
      | cons g gs ih => rw [List.flatten_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
    rw [sumEq,List.map_replicate,List.sum_replicate_nat,windowCounts_sum]
    rfl

theorem combined {d C : Nat} {I : Type} (hn : 513 ≤ N) (hd : 0 < d)
    (stages : List (List I)) (number : stages.length * sigma N ≤ C*N)
    (factors : stages.flatten.length ≤ C*N*d) :
    ((costs (Population.ell N) (allCounts N)).sum + (transformTests d (sigma N) stages).sum) *
      Population.ell N ≤ (528 + 24*C)*N :=
  padded_sum hn hd _ (by rw [(totals N).1]; omega) (by rw [(totals N).2]; omega) stages number factors

end ThinMatmul.BlockVariance
