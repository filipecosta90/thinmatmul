import ThinMatmul.WeightedScanCode

/-!
# Arithmetic schedule for one weighted scan

Each table entry is an invocation of the one-axis network at a
retained prefix and a free input suffix. All output letters of that
invocation are shared, as in the marked scan.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.WeightedRows ThinMatmul.ScanCost
open ThinMatmul.ScanCircuit (turn turn_mem tensor lookup lookup_map tensor_step
  tensor_turn words_length matrix matrix_apply)
open ThinMatmul.Transpose (Network)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A] {K : Type u}
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable (C : Network K J I) (rate : I → A) (d : Nat)

/-- Every scheduled pair is a single invocation of C, so all output
    letters for that pair can reuse the same intermediate results. -/
def keys (j : Nat) : List (List I × List J) :=
  ((words C.outputs.entries j).filter (keep rate)).flatMap fun p =>
    (words C.inputs.entries (d-(j+1))).map fun s => (p,s)

section Execution
variable [CommRing K] [DecidableEq I] [DecidableEq J]

def next (j : Nat) (old : List I → List J → K) : List I → List J → K :=
  let entries := (keys C rate d j).map fun key =>
    (key, C.eval (fun c => old key.1 (c::key.2)))
  fun w s =>
    match w.getLast? with
    | none => 0
    | some i => lookup (w.dropLast,s) (fun _ => 0) entries i

def layer (x : List J → K) : Nat → List I → List J → K
  | 0 => fun _ => x
  | j+1 => next C rate d j (layer x j)

/-- Rotate the input digits back as the scan traverses the output digits
    in cyclic order. Computing this table once gives all successful rows. -/
def runStart (x : List J → K) (i : Nat) : List I → K :=
  let t := layer C rate d (fun s => x (turn (d-i) s)) d
  fun w => t (turn i w) []

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem next_eq (j : Nat) (old : List I → List J → K) {p : List I} {s : List J}
    (h : (p,s) ∈ keys C rate d j) (i : I) :
    next C rate d j old (p++[i]) s = C.eval (fun c => old p (c::s)) i := by
  simp only [next, List.getLast?_concat, List.dropLast_concat]
  rw [lookup_map _ (fun key => C.eval (fun c => old key.1 (c::key.2))) _ h]


theorem layer_correct (x : List J → K) (j : Nat) (hj : j ≤ d)
    (w : List I) (hw : w ∈ words C.outputs.entries j) (hp : keep rate w)
    (s : List J) (hs : s ∈ words C.inputs.entries (d-j)) :
    layer C rate d x j w s =
      tensor C.inputs.entries (matrix C) w (fun t => x (t++s)) := by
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
    have hkeep := keep_prev rate p i hp
    have hk : (p,s) ∈ keys C rate d j :=
      List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hmem,hkeep⟩, List.mem_map.mpr ⟨s,hs,rfl⟩⟩
    rw [layer, next_eq _ _ _ _ _ hk, matrix_apply, tensor_step]
    apply congrArg (ScanCircuit.dot C.inputs.entries (matrix C) i)
    funext c
    apply ih (by omega) p hmem hkeep (c::s)
    have hs' := (mem_words _ _ _).mp hs
    rw [mem_words]
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, hs'.1]; omega
    · intro t ht
      exact C.inputs.covers t

theorem runStart_correct (x : List J → K) (w : List I) (hw : w ∈ words C.outputs.entries d)
    {i : Nat} (hi : i < d) (h : mask rate w i) :
    runStart C rate d x i w = tensor C.inputs.entries (matrix C) w x := by
  have len := ((mem_words _ _ _).mp hw).1
  have hk : keep rate (turn i w) :=
    turn_keep rate w (by omega) h
  unfold runStart
  rw [layer_correct C rate d _ d (Nat.le_refl _) _ (turn_mem _ i hw) hk []
    (by simp [words])]
  simp only [List.append_nil, ← len, tensor_turn]


end Execution

def retained (j : Nat) := ((words C.outputs.entries j).filter (keep rate)).length

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem keys_length (j : Nat) :
    (keys C rate d j).length =
      retained C rate j * C.inputs.size ^ (d-(j+1)) := by
  simp only [keys, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, words_length, Schedule.size, retained]

def costStart : Nat :=
  ((List.range d).map fun j => (keys C rate d j).length * C.cost).sum

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem layer_cost_le (N L : Nat) (hc : N ≤ C.inputs.size * L) :
    ((List.range d).map fun j => (keys C rate d j).length * N).sum ≤
      work (retained C rate) C.inputs.size L d := by
  suffices h : ∀ l : List Nat, (∀ j ∈ l, j < d) →
      (l.map fun j => (keys C rate d j).length * N).sum ≤
      (l.map (level (retained C rate) C.inputs.size L d)).sum from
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

theorem costStart_le (E : Exponential A) (hm : mass rate E C.outputs.entries * 2 ≤ (C.inputs.size:A))
    (L : Nat) (hc : C.cost ≤ C.inputs.size * L) :
    costStart C rate d ≤ 2 * (C.inputs.size ^ d * L) := by
  apply Nat.le_trans (layer_cost_le C rate d _ L hc)
  apply work_bound
  intro j _
  exact few rate E C.outputs.entries hm j (keep rate) (fun _ _ => keep_nonneg rate)

end ThinMatmul.WeightedScan
