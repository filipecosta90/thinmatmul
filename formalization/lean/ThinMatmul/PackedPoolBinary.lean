import ThinMatmul.PackedPoolHistory
import ThinMatmul.BinaryComparison
import ThinMatmul.BinaryGroups
import ThinMatmul.ReaderSwapDigit

/-!
# Pooled digits for the actual binary reader words

The binary implementation calls the parent multiplicity p+1 and
uses 0 and 3 as the ordinary and exchanged labels. The additional
n^d coordinate in its layout is the convolution return.
-/
namespace ThinMatmul.PackedPool
open ThinMatmul.Interpolate ThinMatmul.BinaryBatch
variable {p s V H : Nat} {w w' : Labels s}

theorem reader_width (second branch : Bool) (k : Nat) :
    width (ReaderSwap.p second k,some branch) = ReaderSwap.mult second branch k := by
  cases branch <;> rfl

def encoding (p : Nat) (j : Fin 4) : Event := (p+1,some (decide (j ≠ 0)))

def word (p : Nat) (w : Labels s) : History := (List.ofFn w).map (encoding p)

theorem word_valid (p : Nat) (w : Labels s) : Valid (word p w) := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact Nat.succ_pos _

theorem word_input (p : Nat) (w : Labels s) : input (word p w) = (p+1)^s := by
  simp only [word,input,List.map_map,encoding,Function.comp_def,List.map_const',
    List.length_ofFn,List.prod_replicate_nat]

private theorem encode_output (p : Nat) (l : List (Fin 4)) :
    output (l.map (encoding p)) = (p+2)^(l.count 0) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    change width (encoding p j) * output (l.map (encoding p)) = _
    rw [ih]
    by_cases h : j = 0
    · subst j; simp [width,encoding,Nat.pow_succ']
    · simp [width,encoding,h]

theorem word_output (p : Nat) (w : Labels s) :
    output (word p w) = (p+2)^((List.ofFn w).count 0) := encode_output p _

theorem actual_layout (V p d n : Nat) (w : Labels s) :
    (layout V p d n w).length =
      available V (input (word p w)) (output (word p w)) * n^d := by
  rw [layout_size,word_input,word_output,available,nextDot]
  ac_rfl

theorem types_same (p : Nat) (hw : w ∈ typeWords w') : Same (word p w) (word p w') :=
  fun _ _ => ((((type_words w').2.2 w).mp hw).map (encoding p)).count_eq _

theorem same_exchanges (p : Nat) (hw : Binary w) (hw' : Binary w')
    (same : (List.ofFn w).count 3 = (List.ofFn w').count 3) :
    Same (word p w) (word p w') := by
  apply types_same
  apply ((type_words w').2.2 w).mpr
  apply List.perm_iff_count.mpr
  intro i
  by_cases a : i = 0
  · rw [a,(binary_count hw).1,(binary_count hw').1,same]
  by_cases b : i = 3
  · rw [b,same]
  have zero {u : Labels s} (hu : Binary u) : (List.ofFn u).count i = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
    exact (hu j).elim a b
  rw [zero hw,zero hw']

theorem Same.append {x y x' y' : History} (h : Same x y) (h' : Same x' y') :
    Same (x++x') (y++y') := by
  intro p b
  rw [List.count_append,List.count_append,h p b,h' p b]

/-- The single-batch specialization uses exactly the same layout as
the binary restriction, with no extra convolution coordinate. -/
theorem common_layout (hH : 2 ≤ H) (hw : Binary w) (hw' : Binary w')
    (same : (List.ofFn w).count 3 = (List.ofFn w').count 3) (room : H*(p+1)^s < V) :
    result H V (word p w) ≤ (layout V p 0 1 w').length := by
  rw [actual_layout,Nat.pow_zero,Nat.mul_one]
  exact (common_crop H V hH (word_valid p w) (word_valid p w') (same_exchanges p hw hw' same)
    (by rw [word_input]; exact room)).2

end ThinMatmul.PackedPool
