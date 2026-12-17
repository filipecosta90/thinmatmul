import ThinMatmul.ScanCost

/-!
The semantics of a tensor row. Products of matrix entries give its
coefficients, and cyclic changes of axis order can be undone by rewiring.
-/

namespace ThinMatmul.ScanCircuit

open Lean.Grind ThinMatmul.WeightedRows

universe u
variable {I J T : Type} {K : Type u} [CommRing K]

def sumOn (s : List T) (x : T → K) : K := (s.map x).sum

@[simp] theorem sumOn_nil (x : T → K) : sumOn [] x = 0 := rfl
@[simp] theorem sumOn_cons (t : T) (s : List T) (x : T → K) :
    sumOn (t::s) x = x t + sumOn s x := rfl

theorem sumOn_add (s : List T) (x y : T → K) :
    sumOn s (fun t => x t + y t) = sumOn s x + sumOn s y := by
  induction s <;> simp_all only [sumOn_nil, sumOn_cons] <;> grind

theorem sumOn_mul (s : List T) (a : K) (x : T → K) :
    sumOn s (fun t => a * x t) = a * sumOn s x := by
  induction s <;> simp_all only [sumOn_nil, sumOn_cons] <;> grind

theorem sumOn_zero (s : List T) :
    sumOn s (fun _ => (0:K)) = 0 := by
  induction s <;> simp_all only [sumOn_nil, sumOn_cons] <;> grind

variable (cols : List J) (A : I → J → K)

/-- Dot product of row i with the vector x. -/
def dot (i : I) (x : J → K) : K := sumOn cols (fun j => A i j * x j)

/-- Evaluate one tensor row by definition, first index outermost. -/
def tensor : List I → (List J → K) → K
  | [], x => x []
  | i::w, x => dot cols A i (fun c => tensor w (fun t => x (c::t)))

/-- Explicit product of matrix entries on a pair of words. -/
def coeff (w : List I) (t : List J) : K :=
  ((w.zip t).map (fun e => A e.1 e.2)).prod

private theorem sumOn_append (a b : List T) (f : T → K) :
    sumOn (a++b) f = sumOn a f + sumOn b f := by
  induction a <;> simp_all only [List.nil_append, List.cons_append, sumOn_cons, sumOn_nil] <;> grind

private theorem sumOn_words (d : Nat) (f : List J → K) :
    sumOn (words cols (d+1)) f =
      sumOn cols (fun j => sumOn (words cols d) (fun t => f (j::t))) := by
  rw [words]
  generalize words cols d = ts
  induction cols with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons, sumOn_append, ih, sumOn_cons]
    simp [sumOn, Function.comp_def]

theorem tensor_expansion (w : List I) (x : List J → K) :
    tensor cols A w x =
      sumOn (words cols w.length) (fun t => coeff A w t * x t) := by
  induction w generalizing x with
  | nil => simp [tensor, words, coeff]; grind
  | cons i w ih =>
    rw [tensor, List.length_cons, sumOn_words, dot]
    apply congrArg (sumOn cols)
    funext j
    rw [ih, ← sumOn_mul]
    apply congrArg (sumOn (words cols w.length))
    funext t
    simp only [coeff, List.zip_cons_cons, List.map_cons, List.prod_cons]
    grind

theorem tensor_congr (w : List I) (x y : List J → K)
    (h : ∀ t, t.length = w.length → x t = y t) :
    tensor cols A w x = tensor cols A w y := by
  induction w generalizing x y with
  | nil => exact h [] rfl
  | cons i w ih =>
    rw [tensor, tensor]
    apply congrArg (dot cols A i)
    funext j
    apply ih
    intro t ht
    exact h (j::t) (by simp [ht])

theorem tensor_append (p q : List I) (x : List J → K) :
    tensor cols A (p++q) x =
      tensor cols A p (fun t => tensor cols A q (fun u => x (t++u))) := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [List.cons_append, tensor, tensor]
    apply congrArg (dot cols A i)
    funext j
    rw [ih]
    rfl

theorem tensor_add (p : List I) (x y : List J → K) :
    tensor cols A p (fun t => x t + y t) =
      tensor cols A p x + tensor cols A p y := by
  simp only [tensor_expansion, Semiring.left_distrib, sumOn_add]

theorem tensor_mul (p : List I) (a : K) (x : List J → K) :
    tensor cols A p (fun t => a * x t) = a * tensor cols A p x := by
  rw [tensor_expansion, tensor_expansion, ← sumOn_mul]
  apply congrArg (sumOn _)
  funext t
  grind

theorem tensor_sum (p : List I) (s : List T) (x : T → List J → K) :
    tensor cols A p (fun t => sumOn s (fun k => x k t)) =
      sumOn s (fun k => tensor cols A p (x k)) := by
  induction s with
  | nil => simp [tensor_expansion, Semiring.mul_zero, sumOn_zero]
  | cons k s ih =>
    simp only [sumOn_cons, tensor_add, ih]

theorem tensor_dot (p : List I) (i : I) (x : J → List J → K) :
    tensor cols A p (fun t => dot cols A i (fun j => x j t)) =
      dot cols A i (fun j => tensor cols A p (x j)) := by
  simp only [dot, tensor_sum, tensor_mul]

theorem tensor_swap (p q : List I) (x : List J → List J → K) :
    tensor cols A p (fun t => tensor cols A q (x t)) =
      tensor cols A q (fun u => tensor cols A p (fun t => x t u)) := by
  induction q generalizing x with
  | nil => rfl
  | cons i q ih =>
    simp only [tensor]
    rw [tensor_dot]
    apply congrArg (dot cols A i)
    funext j
    exact ih (fun t u => x t (j::u))

/-- Cyclically shift a length d word by i positions, where i ≤ d. -/
def turn (i : Nat) (w : List T) := w.drop i ++ w.take i

@[simp] theorem turn_length (i : Nat) (w : List T) :
    (turn i w).length = w.length := by
  simp only [turn, List.length_append, List.length_drop, List.length_take]
  omega

theorem turn_mem {w : List T} {d : Nat} (rows : List T) (i : Nat)
    (hw : w ∈ words rows d) : turn i w ∈ words rows d := by
  rw [mem_words] at *
  refine ⟨by rw [turn_length, hw.1], ?_⟩
  intro t ht
  apply hw.2
  exact (List.mem_append.mp ht).elim List.mem_of_mem_drop List.mem_of_mem_take

theorem tensor_turn (w : List I) (x : List J → K) (i : Nat) :
    tensor cols A (turn i w) (fun t => x (turn (w.length - i) t)) =
      tensor cols A w x := by
  rw [turn, tensor_append, tensor_swap]
  conv => rhs; rw [← List.take_append_drop i w, tensor_append]
  apply tensor_congr
  intro t _
  apply tensor_congr
  intro u hu
  rw [List.length_drop] at hu
  simp only [turn, ← hu, List.drop_left, List.take_left]

theorem tensor_step (p : List I) (i : I) (x : List J → K) (s : List J) :
    tensor cols A (p ++ [i]) (fun t => x (t++s)) =
      dot cols A i (fun j => tensor cols A p (fun t => x (t++j::s))) := by
  rw [tensor_append]
  simp only [tensor, List.append_assoc, List.singleton_append]
  rw [tensor_dot]

open ThinMatmul.CyclicScans ThinMatmul.ScanCost

def keep (mark : I → Bool) (a b : Nat) (w : List I) :=
  succeeds (score a b w.length (marksOf w mark)) w.length 0

private theorem prefix_eq (s t : Nat → Int) (k : Nat) (h : ∀ j < k, s j = t j) :
    partialSum s k = partialSum t k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialSum, partialSum, ih (fun j h' => h j (by omega)), h _ (by omega)]

theorem keep_prev (mark : I → Bool) (a b : Nat) (p : List I) (i : I)
    (h : keep mark a b (p++[i])) : keep mark a b p := by
  unfold keep at *
  rw [succeeds_iff] at *
  intro k hk
  have h' := h k (by simp; omega)
  rw [← prefix_eq _ _ k _] at h'
  · exact h'
  · intro j hj
    have hj' : j < p.length := by omega
    have hj'' : j < (p++[i]).length := by simp; omega
    simp only [score, Nat.zero_add, Nat.mod_eq_of_lt hj', Nat.mod_eq_of_lt hj'',
      marksOf, dite_eq_left hj', dite_eq_left hj'', List.getElem_append_left hj']

private theorem turn_index (w : List I) {i j : Nat} (hi : i < w.length) (hj : j < w.length) :
    (turn i w)[j]'(by simpa using hj) = w[(i+j)%w.length]'(Nat.mod_lt _ (by omega)) := by
  by_cases h : j < (w.drop i).length
  · have hl : i+j < w.length := by simp at h; omega
    simp only [turn, List.getElem_append_left h, List.getElem_drop, Nat.mod_eq_of_lt hl]
  · have hh : (w.drop i).length ≤ j := by omega
    simp only [List.length_drop] at h
    have eq : (i+j)%w.length = j - (w.drop i).length := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), List.length_drop]
      omega
    simp only [turn, List.getElem_append_right hh, List.getElem_take, eq]

theorem turn_keep (mark : I → Bool) (a b : Nat) (w : List I) {i : Nat}
    (hi : i < w.length) (h : succeeds (score a b w.length (marksOf w mark)) w.length i) :
    keep mark a b (turn i w) := by
  unfold keep
  rw [turn_length, succeeds_iff]
  rw [succeeds_iff] at h
  intro k hk
  have h' := h k hk
  suffices hEq :
      partialSum (fun j => score a b w.length (marksOf (turn i w) mark) (0+j)) k =
      partialSum (fun j => score a b w.length (marksOf w mark) (i+j)) k by
    rwa [hEq]
  apply prefix_eq
  intro j hj
  have hj' : j < w.length := by omega
  have ht : j < (turn i w).length := by simpa using hj'
  have hm : (i+j)%w.length < w.length := Nat.mod_lt _ (by omega)
  simp only [score, Nat.zero_add, Nat.mod_eq_of_lt hj', marksOf, dite_eq_left ht, dite_eq_left hm,
    turn_index w hi hj']

end ThinMatmul.ScanCircuit
