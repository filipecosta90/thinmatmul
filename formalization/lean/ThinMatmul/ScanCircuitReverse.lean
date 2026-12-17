import ThinMatmul.ScanCircuit

/-!
# Transposing the selected tensor-row scans of the earlier marked-row lemma

The output at word p ++ [i] and suffix s of one layer came from the
i-th port of the invocation (p,s). Thus the reverse scan can use the
same keys with the transposed base network. After the final lookup
each requested word is assigned once, to its first successful start.
-/

namespace ThinMatmul.ScanCircuit
open Lean.Grind ThinMatmul.WeightedRows ThinMatmul.CyclicScans ThinMatmul.ScanCost
open ThinMatmul.Transpose (Network)

universe u
variable {I J T : Type} {K : Type u}

theorem keep_append (mark : I → Bool) (a b : Nat) (p q : List I)
    (h : keep mark a b (p++q)) : keep mark a b p := by
  induction q generalizing p with
  | nil => simpa using h
  | cons i q ih =>
    apply keep_prev mark a b p i
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using h

theorem turn_undo (w : List T) (i : Nat) :
    turn (w.length-i) (turn i w) = w := by
  rw [turn, turn, ← List.length_drop (i := i) (l := w), List.drop_left, List.take_left,
    List.take_append_drop]

theorem tensor_zero [CommRing K] (cols : List J) (A : I → J → K) (w : List I) :
    tensor cols A w (fun _ => 0) = 0 := by
  simp [tensor_expansion, Semiring.mul_zero, sumOn_zero]

variable (C : Network K J I) (mark : I → Bool) (a b d : Nat)

section Reverse
variable [CommRing K] [DecidableEq I] [DecidableEq J]

/-- Reverse a single layer, one transposed invocation per forward key. -/
def backStep (j : Nat) (later : List I → List J → K) : List I → List J → K :=
  let entries := (keys C mark a b d j).map fun key =>
    (key, C.transpose.eval (fun i => later (key.1++[i]) key.2))
  fun p t =>
    if keep mark a b p then
      match t with
      | [] => 0
      | c::s => lookup (p,s) (fun _ => 0) entries c
    else 0

def backLayer (y : List I → K) : Nat → List I → List J → K
  | 0 => fun w _ => if keep mark a b w then y w else 0
  | n+1 => backStep C mark a b d (d-(n+1)) (backLayer y n)

theorem backStep_eq (j : Nat) (later : List I → List J → K) {p : List I} {s : List J}
    (h : (p,s) ∈ keys C mark a b d j) (hp : keep mark a b p) (c : J) :
    backStep C mark a b d j later p (c::s) =
      C.transpose.eval (fun i => later (p++[i]) s) c := by
  simp only [backStep, hp, ite_true]
  rw [lookup_map _ (fun key => C.transpose.eval (fun i => later (key.1++[i]) key.2)) _ h]

/-- A reversed layer suffix computes a row of the transposed tensor.
    Its input is zero on words that failed any prefix test. -/
theorem backLayer_correct (y : List I → K) (n : Nat) (hn : n ≤ d)
    (p : List I) (hp : p ∈ words C.outputs.entries (d-n))
    (s : List J) (hs : s ∈ words C.inputs.entries n) :
    backLayer C mark a b d y n p s =
      tensor C.outputs.entries (fun j i => matrix C i j) s
        (fun q => if keep mark a b (p++q) then y (p++q) else 0) := by
  induction n generalizing p s with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero ((mem_words _ _ _).mp hs).1
    subst s
    simp only [backLayer, tensor, List.append_nil]
  | succ n ih =>
    cases s with
    | nil => simp [mem_words] at hs
    | cons c s =>
      have hs' : s ∈ words C.inputs.entries n := by
        simp only [mem_words, List.length_cons, Nat.succ.injEq] at hs ⊢
        exact ⟨hs.1, fun t ht => C.inputs.covers t⟩
      by_cases hkeep : keep mark a b p = true
      · have hk : (p,s) ∈ keys C mark a b d (d-(n+1)) := by
          refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp,hkeep⟩,
            List.mem_map.mpr ⟨s, ?_, rfl⟩⟩
          rwa [show d-(d-(n+1)+1) = n by omega]
        rw [backLayer, backStep_eq _ _ _ _ _ _ _ hk hkeep, C.transpose_apply, tensor]
        unfold dot sumOn
        apply congrArg List.sum
        apply congrArg (List.map · C.outputs.entries)
        funext i
        apply congrArg (C.eval (ThinMatmul.Transpose.basis c) i * ·)
        have hpi : p++[i] ∈ words C.outputs.entries (d-n) := by
          have plen := ((mem_words _ _ _).mp hp).1
          rw [mem_words]
          refine ⟨by simp only [List.length_append, List.length_singleton, plen]; omega, ?_⟩
          exact fun t _ => C.outputs.covers t
        rw [ih (by omega) _ hpi _ hs']
        simp only [List.append_assoc, List.singleton_append]
      · have hnone : ∀ q, ¬keep mark a b (p++q) := fun q h => hkeep (keep_append _ _ _ _ _ h)
        simp only [backLayer, backStep, hkeep, Bool.false_eq_true, ite_false, hnone, tensor_zero]


/-- Evaluate the reverse scan for one starting position. Inputs y are
    indexed by the original, unrotated output words. -/
def backStart (y : List I → K) (i : Nat) : List J → K :=
  let t := backLayer C mark a b d (fun q => y (turn (d-i) q)) d
  fun s => t [] (turn i s)

theorem backStart_correct (y : List I → K) {i : Nat} (hi : i < d)
    (support : ∀ w : List I, w.length = d →
      ¬succeeds (score a b d (marksOf w mark)) d i → y w = 0)
    (s : List J) (hs : s ∈ words C.inputs.entries d) :
    backStart C mark a b d y i s =
      tensor C.outputs.entries (fun j k => matrix C k j) s y := by
  have hlen := ((mem_words _ _ _).mp hs).1
  unfold backStart
  rw [backLayer_correct C mark a b d _ d (Nat.le_refl _) [] (by simp [words])
    _ (turn_mem _ i hs)]
  apply Eq.trans _ (tensor_turn C.outputs.entries (fun j k => matrix C k j) s y i)
  apply tensor_congr
  intro q hq
  rw [turn_length, hlen] at hq
  simp only [List.nil_append, hlen]
  split
  · rfl
  · rename_i hbad
    have hlen' : (turn (d-i) q).length = d := by simpa using hq
    symm
    apply support _ hlen'
    intro h
    have ht := turn_keep mark a b (turn (d-i) q) (i := i) (by omega)
      (by simpa [hlen'] using h)
    have inv := turn_undo q (d-i)
    rw [hq, show d-(d-i)=i by omega] at inv
    rw [inv] at ht
    contradiction

/-- The designated copy of a requested output row receives its input in
    the reverse scan. Subsequent successful copies receive zero. -/
def assign (y : List I → K) (i : Nat) (w : List I) : K :=
  if cutoff (a*d) b ≤ w.countP mark then
    if (List.range d).find? (succeeds (score a b d (marksOf w mark)) d) = some i
    then y w else 0
  else 0

omit [DecidableEq I] in
theorem assign_support (y : List I → K) (i : Nat) (w : List I)
    (h : ¬succeeds (score a b d (marksOf w mark)) d i) :
    assign mark a b d y i w = 0 := by
  unfold assign
  split
  · split
    · rename_i hf; exact False.elim (h (List.find?_some hf))
    · rfl
  · rfl

private theorem sumOn_select (l : List Nat) (i : Nat) (hn : l.Nodup)
    (x : K) : sumOn l (fun j => if some i = some j then x else 0) =
      if i ∈ l then x else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hn
    rw [sumOn_cons, ih hn.2]
    by_cases h : i = j
    · subst i; simp [hn.1, Semiring.add_zero]
    · simp [h, AddCommMonoid.zero_add]

omit [DecidableEq I] in
theorem sum_assign (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (y : List I → K)
    (w : List I) (hw : w.length = d) :
    sumOn (List.range d) (fun i => assign mark a b d y i w) =
      if cutoff (a*d) b ≤ w.countP mark then y w else 0 := by
  by_cases high : cutoff (a*d) b ≤ w.countP mark
  · have hcov := word_coverage w mark hb (a := a) (by simpa [hw] using high)
    rw [hw] at hcov
    have hpos : 0 < starts (score a b d (marksOf w mark)) d := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he, Nat.zero_mul] at hcov
      have := Nat.mul_pos ha hd
      omega
    obtain ⟨i, hi, hs⟩ := List.countP_pos_iff.mp hpos
    cases hf : (List.range d).find? (succeeds (score a b d (marksOf w mark)) d) with
    | none => exact False.elim (List.find?_eq_none.mp hf i hi hs)
    | some j =>
      simp only [assign, high, ite_true, hf, sumOn_select _ j List.nodup_range,
        List.mem_of_find?_eq_some hf]
  · simp [assign, high, sumOn_zero]

def reverse (y : List I → K) : List J → K :=
  let tables := (List.range d).map fun i => (i, backStart C mark a b d (assign mark a b d y i) i)
  fun s =>
    if d = 0 then y []
    else sumOn (List.range d) (fun i => lookup i (fun _ => 0) tables s)

private theorem sumOn_congr (l : List T) (f g : T → K)
    (h : ∀ t ∈ l, f t = g t) : sumOn l f = sumOn l g := by
  unfold sumOn
  rw [List.map_congr_left h]

theorem reverse_correct (ha : 0 < a) (hb : 0 < b) (y : List I → K)
    (s : List J) (hs : s ∈ words C.inputs.entries d) :
    reverse C mark a b d y s =
      tensor C.outputs.entries (fun j k => matrix C k j) s
        (fun w => if cutoff (a*d) b ≤ w.countP mark then y w else 0) := by
  have hlen := ((mem_words _ _ _).mp hs).1
  unfold reverse
  split
  · rename_i hd
    have hs0 := List.eq_nil_of_length_eq_zero (hlen.trans hd)
    rw [hs0, tensor, ite_eq_left ((cutoff_le_iff hb).mpr (by simp [hd]))]
  · rename_i hd
    suffices h : _ = sumOn (List.range d) (fun i =>
        tensor C.outputs.entries (fun j k => matrix C k j) s (assign mark a b d y i)) by
      apply h.trans
      rw [← tensor_sum]
      apply tensor_congr
      intro w hw
      exact sum_assign mark a b d ha hb (Nat.pos_of_ne_zero hd) _ _ (hw.trans hlen)
    apply sumOn_congr
    intro i hi
    rw [lookup_map _ (fun j => backStart C mark a b d (assign mark a b d y j) j) _ hi]
    exact backStart_correct C mark a b d _ (List.mem_range.mp hi)
      (fun w _ => assign_support mark a b d y i w) s hs

end Reverse

/-- The reverse scan uses the same invocations, in reverse order. We
    charge all d additions per input word when accumulating the scans. -/
def backCostStart : Nat :=
  ((List.range d).map fun j => (keys C mark a b d j).length * C.transpose.cost).sum

def reverseCost : Nat := d * backCostStart C mark a b d + d * C.inputs.size ^ d

private theorem partition (rows : List I) :
    rows.countP (fun i => !mark i) + rows.countP mark = rows.length := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    cases h : mark i <;> simp [h] <;> omega

theorem transpose_budget (L : Nat) (hL : 0 < L) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    C.transpose.cost ≤ C.inputs.size * (2*L) := by
  have few : C.outputs.entries.countP mark ≤ C.inputs.size := by
    apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ha)).mp
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 16))) gap
  have h := partition mark C.outputs.entries
  rw [hm] at h
  have step := C.cost_transpose
  have small := Nat.le_mul_of_pos_right C.inputs.size hL
  rw [Nat.mul_left_comm] -- 2 * (m * L)
  unfold Schedule.size at *
  omega

theorem reverseCost_le (L : Nat) (hL : 0 < L) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    reverseCost C mark a b d ≤ 5 * d * C.inputs.size ^ d * L := by
  have step : backCostStart C mark a b d ≤
      work (retained C.outputs.entries mark a b) C.inputs.size (2*L) d :=
    layer_cost_le C mark a b d _ _ (transpose_budget C mark a b L hL hc ha hm gap)
  have h := Nat.le_trans (Nat.mul_le_mul_left d step)
    (marked_scans C.outputs.entries mark ha hb hm rfl gap (2*L) d).2.2
  have small := Nat.le_mul_of_pos_right (d * C.inputs.size ^ d) hL
  unfold reverseCost
  grind

section Matrix
variable [CommRing K]

theorem coeff_swap (A : I → J → K) (s : List J) (w : List I) :
    coeff (fun j i => A i j) s w = coeff A w s := by
  induction s generalizing w with
  | nil => simp [coeff]
  | cons j s ih =>
    cases w with
    | nil => simp [coeff]
    | cons i w =>
      simp only [coeff, List.zip_cons_cons, List.map_cons, List.prod_cons] at *
      rw [ih]

theorem sumOn_filter (l : List T) (f : T → K) (p : T → Bool) :
    sumOn l (fun t => f t * (if p t then (1:K) else 0)) =
      sumOn (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    cases h : p i <;> simp [h, ih, Semiring.mul_one, Semiring.mul_zero, AddCommMonoid.zero_add]

/-- Reverse formula on the rows selected by the paper. Each coefficient
    is exactly the corresponding coefficient of the forward scan. -/
theorem reverse_expansion [DecidableEq I] [DecidableEq J]
    (ha : 0 < a) (hb : 0 < b) (y : List I → K)
    (s : List J) (hs : s ∈ words C.inputs.entries d) :
    reverse C mark a b d y s =
      sumOn ((words C.outputs.entries d).filter (fun w => decide (cutoff (a*d) b ≤ w.countP mark)))
        (fun w => coeff (matrix C) w s * y w) := by
  rw [reverse_correct C mark a b d ha hb y s hs, tensor_expansion, ((mem_words _ _ _).mp hs).1,
    ← sumOn_filter]
  apply congrArg (sumOn _)
  funext w
  rw [coeff_swap]
  by_cases h : cutoff (a*d) b ≤ w.countP mark <;> simp [h, Semiring.mul_one, Semiring.mul_zero]

/-- The reverse circuit simultaneously computes every coordinate of the
    transposed submatrix in at most 5 d m^d L scalar operations. -/
theorem backward [DecidableEq I] [DecidableEq J]
    (L : Nat) (hL : 0 < L) (hc : C.cost ≤ C.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : C.outputs.entries.countP (fun x => !mark x) = C.inputs.size)
    (gap : 16^b * (C.outputs.entries.countP mark)^a ≤ C.inputs.size^a) :
    reverseCost C mark a b d ≤ 5 * d * C.inputs.size ^ d * L ∧
    ∀ (y : List I → K) (s : List J), s ∈ words C.inputs.entries d →
      reverse C mark a b d y s =
        sumOn ((words C.outputs.entries d).filter (fun w => decide (cutoff (a*d) b ≤ w.countP mark)))
          (fun w => coeff (matrix C) w s * y w) :=
  ⟨reverseCost_le C mark a b d L hL hc ha hb hm gap, reverse_expansion C mark a b d ha hb⟩

end Matrix
end ThinMatmul.ScanCircuit
