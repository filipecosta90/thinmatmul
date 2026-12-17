import ThinMatmul.ScanCircuitTensor
import ThinMatmul.Transpose

/-!
# Executable forward scans for the earlier marked-row lemma

Each key in one layer names one copy of a fixed linear network. Keys
are pairs of a surviving output prefix and a free input suffix. Layer
outputs are stored before any lookup by the next layer. The count is
an arithmetic cost, charging the base network's input scatter and its
gates each time. Traversing keys and reading old values model wiring.
-/

namespace ThinMatmul.ScanCircuit

open Lean.Grind ThinMatmul.WeightedRows ThinMatmul.CyclicScans ThinMatmul.ScanCost
open ThinMatmul.Transpose (Network)

universe u v
variable {I J T : Type} {V : Type v} {K : Type u}

def lookup [DecidableEq T] (key : T) (fallback : V) : List (T × V) → V
  | [] => fallback
  | (k,y)::rest => if k = key then y else lookup key fallback rest

theorem lookup_map [DecidableEq T] (s : List T) (f : T → V) (z : V) {k : T}
    (hk : k ∈ s) : lookup k z (s.map (fun i => (i, f i))) = f k := by
  induction s with
  | nil => simp at hk
  | cons i s ih =>
    rw [List.map_cons, lookup]
    split
    · subst i; rfl
    · exact ih (by grind)

variable (C : Network K J I) (mark : I → Bool) (a b d : Nat)

/-- Every scheduled pair is a single invocation of C, so all output
    letters for that pair can reuse the same intermediate results. -/
def keys (j : Nat) : List (List I × List J) :=
  ((words C.outputs.entries j).filter (keep mark a b)).flatMap fun p =>
    (words C.inputs.entries (d-(j+1))).map fun s => (p,s)

section Execution
variable [CommRing K] [DecidableEq I] [DecidableEq J]

def next (j : Nat) (old : List I → List J → K) : List I → List J → K :=
  let entries := (keys C mark a b d j).map fun key =>
    (key, C.eval (fun c => old key.1 (c::key.2)))
  fun w s =>
    match w.getLast? with
    | none => 0
    | some i => lookup (w.dropLast,s) (fun _ => 0) entries i

def layer (x : List J → K) : Nat → List I → List J → K
  | 0 => fun _ => x
  | j+1 => next C mark a b d j (layer x j)

/-- Rotate the input digits back as the scan traverses the output digits
    in cyclic order. Computing this table once gives all successful rows. -/
def runStart (x : List J → K) (i : Nat) : List I → K :=
  let t := layer C mark a b d (fun s => x (turn (d-i) s)) d
  fun w => t (turn i w) []

/-- One table per start. Read a successful copy of each requested row.
    The depth zero tensor is the identity on the empty word. -/
def run (x : List J → K) : List I → K :=
  let tables := (List.range d).map fun i => (i, runStart C mark a b d x i)
  fun w =>
    if d = 0 then x []
    else match (List.range d).find? (succeeds (score a b d (marksOf w mark)) d) with
      | none => 0
      | some i => lookup i (fun _ => 0) tables w

theorem next_eq (j : Nat) (old : List I → List J → K) {p : List I} {s : List J}
    (h : (p,s) ∈ keys C mark a b d j) (i : I) :
    next C mark a b d j old (p++[i]) s = C.eval (fun c => old p (c::s)) i := by
  simp only [next, List.getLast?_concat, List.dropLast_concat]
  rw [lookup_map _ (fun key => C.eval (fun c => old key.1 (c::key.2))) _ h]

variable (A : I → J → K)
    (hC : ∀ (x : J → K) (i : I), C.eval x i = dot C.inputs.entries A i x)
include hC

theorem layer_correct (x : List J → K) (j : Nat) (hj : j ≤ d)
    (w : List I) (hw : w ∈ words C.outputs.entries j) (hp : keep mark a b w)
    (s : List J) (hs : s ∈ words C.inputs.entries (d-j)) :
    layer C mark a b d x j w s =
      tensor C.inputs.entries A w (fun t => x (t++s)) := by
  induction j generalizing w s with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero ((mem_words _ _ _).mp hw).1
    subst w; rfl
  | succ j ih =>
    have hw' := (mem_words _ _ _).mp hw
    obtain ⟨p, i, rfl⟩ : ∃ (p : List I) (i : I), w = p ++ [i] := by
      have hne : w ≠ [] := by intro h; simp [h] at hw'
      exact ⟨_, _, (List.take_append_getLast w hne).symm⟩
    have hmem : p ∈ words C.outputs.entries j := by
      rw [mem_words]
      exact ⟨by simpa using hw'.1, fun t ht => hw'.2 t (List.mem_append.mpr (.inl ht))⟩
    have hkeep := keep_prev mark a b p i hp
    have hk : (p,s) ∈ keys C mark a b d j :=
      List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hmem,hkeep⟩, List.mem_map.mpr ⟨s,hs,rfl⟩⟩
    rw [layer, next_eq _ _ _ _ _ _ _ hk, hC, tensor_step]
    apply congrArg (dot C.inputs.entries A i)
    funext c
    apply ih (by omega) p hmem hkeep (c::s)
    have hs' := (mem_words _ _ _).mp hs
    rw [mem_words]
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, hs'.1]; omega
    · intro t ht
      exact C.inputs.covers t

theorem runStart_correct (x : List J → K) (w : List I) (hw : w ∈ words C.outputs.entries d)
    {i : Nat} (hi : i < d) (h : succeeds (score a b d (marksOf w mark)) d i) :
    runStart C mark a b d x i w = tensor C.inputs.entries A w x := by
  have len := ((mem_words _ _ _).mp hw).1
  have hk : keep mark a b (turn i w) :=
    turn_keep mark a b w (by omega) (by simpa [len] using h)
  unfold runStart
  rw [layer_correct C mark a b d A hC _ d (Nat.le_refl _) _ (turn_mem _ i hw) hk []
    (by simp [words])]
  simp only [List.append_nil, ← len, tensor_turn]


/-- The result is simultaneously correct on every requested output.
    This includes the empty tensor power, which has no successful starts. -/
theorem run_correct (ha : 0 < a) (hb : 0 < b)
    (x : List J → K) (w : List I) (hw : w ∈ words C.outputs.entries d)
    (high : cutoff (a*d) b ≤ w.countP mark) :
    run C mark a b d x w = tensor C.inputs.entries A w x := by
  have len := ((mem_words _ _ _).mp hw).1
  unfold run
  split
  · rename_i hd
    have hw0 := List.eq_nil_of_length_eq_zero (len.trans hd)
    rw [hw0]; rfl
  · rename_i hd
    split
    · rename_i hnone
      have hcov := word_coverage w mark hb (a := a) (by simpa [len] using high)
      rw [len] at hcov
      have hpos : 0 < starts (score a b d (marksOf w mark)) d := by
        apply Nat.pos_of_ne_zero; intro he
        have := Nat.mul_pos ha (Nat.pos_of_ne_zero hd)
        rw [he, Nat.zero_mul] at hcov
        omega
      obtain ⟨i, hi, hs⟩ := List.countP_pos_iff.mp hpos
      exact False.elim (List.find?_eq_none.mp hnone i hi hs)
    · rename_i i hi
      have hi' := List.mem_of_find?_eq_some hi
      rw [lookup_map _ (runStart C mark a b d x) _ hi']
      exact runStart_correct C mark a b d A hC x w hw (List.mem_range.mp hi') (List.find?_some hi)

end Execution

theorem words_length (s : List T) (n : Nat) :
    (words s n).length = s.length ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp [words, List.length_flatMap, List.map_const', List.sum_replicate_nat, ih, Nat.pow_succ']

theorem keys_length (j : Nat) :
    (keys C mark a b d j).length =
      retained C.outputs.entries mark a b j * C.inputs.size ^ (d-(j+1)) := by
  simp only [keys, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, words_length, Schedule.size]
  unfold retained
  rw [List.countP_eq_length_filter]
  apply congrArg (· * _)
  congr 1
  apply List.filter_congr
  intro w hw
  unfold keep
  rw [((mem_words _ _ _).mp hw).1]

/-- Charge C once for each scheduled key, summing over executed layers. -/
def costStart : Nat :=
  ((List.range d).map fun j => (keys C mark a b d j).length * C.cost).sum

def cost : Nat := d * costStart C mark a b d

theorem layer_cost_le (N L : Nat) (hc : N ≤ C.inputs.size * L) :
    ((List.range d).map fun j => (keys C mark a b d j).length * N).sum ≤
      work (retained C.outputs.entries mark a b) C.inputs.size L d := by
  suffices h : ∀ l : List Nat, (∀ j ∈ l, j < d) →
      (l.map fun j => (keys C mark a b d j).length * N).sum ≤
      (l.map (level (retained C.outputs.entries mark a b) C.inputs.size L d)).sum from
    h (List.range d) (fun _ hh => List.mem_range.mp hh)
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    intro hl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    apply Nat.add_le_add _ (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))
    have h := hl j List.mem_cons_self
    apply Nat.le_trans (Nat.mul_le_mul_left _ hc)
    rw [keys_length, level, show d-j = d-(j+1)+1 by omega, Nat.pow_succ]
    exact Nat.le_of_eq (by simp only [Nat.mul_assoc])

theorem costStart_le (L : Nat) (hc : C.cost ≤ C.inputs.size * L) :
    costStart C mark a b d ≤ work (retained C.outputs.entries mark a b) C.inputs.size L d :=
  layer_cost_le C mark a b d C.cost L hc

theorem cost_le (L : Nat) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    cost C mark a b d ≤ d * (2 * (C.inputs.size ^ d * L)) := by
  exact Nat.le_trans (Nat.mul_le_mul_left _ (costStart_le C mark a b d L hc))
    (marked_scans C.outputs.entries mark ha hb hm rfl gap L d).2.2

/-- For a given linear circuit realizing A in at most mL operations, the
    separate forward scans of the earlier marked-row lemma return every requested tensor row
    within the total arithmetic bound 2 d m^d L. -/
theorem forward [CommRing K] [DecidableEq I] [DecidableEq J]
    (A : I → J → K)
    (hC : ∀ (x : J → K) (i : I), C.eval x i = dot C.inputs.entries A i x)
    (L : Nat) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    cost C mark a b d ≤ d * (2 * (C.inputs.size ^ d * L)) ∧
    ∀ (x : List J → K) (w : List I), w ∈ words C.outputs.entries d →
      cutoff (a*d) b ≤ w.countP mark →
      run C mark a b d x w =
        sumOn (words C.inputs.entries d) (fun t => coeff A w t * x t) := by
  refine ⟨cost_le C mark a b d L hc ha hb hm gap, ?_⟩
  intro x w hw high
  rw [run_correct C mark a b d A hC ha hb x w hw high, tensor_expansion,
    ((mem_words _ _ _).mp hw).1]

open ThinMatmul.Transpose

/-- The actual matrix of the base program; entries are determined by
    readout on the coordinate inputs. -/
def matrix [CommRing K] [DecidableEq J] (i : I) (j : J) := C.eval (basis j) i

theorem matrix_apply [CommRing K] [DecidableEq I] [DecidableEq J] (x : J → K) (i : I) :
    C.eval x i = dot C.inputs.entries (matrix C) i x := by
  have h := C.eval_transpose x (basis i)
  rw [pairing_swap C.outputs.entries, pairing_basis _ C.outDistinct,
    pairing_swap C.inputs.entries] at h
  simp only [dot, sumOn, matrix, pairing, Network.transpose_entry] at *
  exact h

/-- No linearity assumption on C is needed when A is its coefficient matrix. -/
theorem forward_matrix [CommRing K] [DecidableEq I] [DecidableEq J]
    (L : Nat) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    cost C mark a b d ≤ d * (2 * (C.inputs.size ^ d * L)) ∧
    ∀ (x : List J → K) (w : List I), w ∈ words C.outputs.entries d →
      cutoff (a*d) b ≤ w.countP mark →
      run C mark a b d x w =
        sumOn (words C.inputs.entries d) (fun t => coeff (matrix C) w t * x t) :=
  forward C mark a b d (matrix C) (matrix_apply C) L hc ha hb hm gap

end ThinMatmul.ScanCircuit
