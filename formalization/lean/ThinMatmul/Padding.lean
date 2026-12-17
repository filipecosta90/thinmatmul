import ThinMatmul.Block

/-! A finite indexing convention and zero padding for arbitrary side lengths. -/

namespace ThinMatmul
open Lean.Grind

universe u
variable {K : Type u} [CommRing K] {n : Nat}

abbrev Square (n : Nat) := Fin n × Fin n
abbrev Columns (n : Nat) := Fin n × Bool

/-- The two columns of the actual, unpadded matrix product. -/
def matmulTwo (M : Square n → K) (V : Columns n → K) (o : Columns n) : K :=
  dot (fun j => M (o.1, j)) (fun j => V (j, o.2))

namespace Padding

def side (n : Nat) : Nat := (n+1)/2

theorem covers (n : Nat) : n ≤ side n + side n := by unfold side; omega

def globalRow (b : Bool) (i : Fin (side n)) : Nat :=
  if b then side n + i.val else i.val

def half (i : Fin n) : Bool := decide (side n ≤ i.val)

def position (i : Fin n) : Fin (side n) :=
  ⟨if i.val < side n then i.val else i.val - side n, by
    have h := covers n
    split <;> omega⟩

@[simp] theorem unpad (i : Fin n) :
    globalRow (half i) (position i) = i.val := by
  simp only [globalRow, half, position, decide_eq_true_eq]
  split <;> split <;> omega

def pad (u : Fin n → K) (i : Nat) : K :=
  if h : i < n then u ⟨i,h⟩ else 0

private theorem sum_append (u v : List K) : (u ++ v).sum = u.sum + v.sum := by
  induction u with
  | nil => simp; grind
  | cons a u ih =>
    simp only [List.cons_append, List.sum_cons, ih]
    grind

private theorem fin_range (n : Nat) (f : Nat → K) :
    ((List.finRange n).map (fun i => f i.val)).sum = ((List.range n).map f).sum := by
  have h : ((List.finRange n).map Fin.val) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← h, List.map_map]
  rfl

private theorem pad_range (f : Nat → K) (hf : ∀ i, n ≤ i → f i = 0)
    {m : Nat} (h : n ≤ m) :
    ((List.range n).map f).sum = ((List.range m).map f).sum := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    rw [ih, List.range_succ, List.map_append, sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf m hm]
    grind

/-- Padding to two equally sized halves and splitting the contraction
preserves the dot product, including for odd and zero lengths. -/
theorem dot_split (u v : Fin n → K) :
    dot u v =
      dot (s := side n) (fun j => pad u j.val) (fun j => pad v j.val) +
      dot (s := side n) (fun j => pad u (side n + j.val))
        (fun j => pad v (side n + j.val)) := by
  let f := fun i => pad u i * pad v i
  have hf (i) (h : n ≤ i) : f i = 0 := by
    simp only [f, pad, dite_eq_right (Nat.not_lt.mpr h)]
    grind
  have huv : (fun j : Fin n => u j * v j) = (fun j : Fin n => f j.val) := by
    funext j
    simp [f, pad]
  unfold dot
  rw [huv, fin_range n f, pad_range f hf (covers n), List.range_add, List.map_append,
    sum_append, List.map_map]
  rw [← fin_range (side n) f, ← fin_range (side n) (f ∘ (fun j => side n + j))]
  rfl

def matrix (n i j : Nat) : Form (Square n) :=
  if h : i < n then
    if k : j < n then .read (⟨i,h⟩, ⟨j,k⟩) else .zero
  else .zero

def vector (n : Nat) (b : Bool) (j : Nat) : Form (Columns n) :=
  if k : j < n then .read (⟨j,k⟩,b) else .zero

@[simp] theorem matrix_cost (n i j : Nat) : (matrix n i j).cost = 0 := by
  unfold matrix
  split
  · split <;> rfl
  · rfl

@[simp] theorem vector_cost (n : Nat) (b : Bool) (j : Nat) : (vector n b j).cost = 0 := by
  unfold vector
  split <;> rfl

theorem matrix_eval (M : Square n → K) (i : Fin n) (j : Nat) :
    (matrix n i.val j).eval M = pad (fun k => M (i,k)) j := by
  simp only [matrix, dite_eq_left i.isLt, pad]
  split <;> rfl

theorem vector_eval (V : Columns n → K) (b : Bool) (j : Nat) :
    (vector n b j).eval V = pad (fun k => V (k,b)) j := by
  unfold vector pad
  split <;> rfl

def block (n : Nat) (b : Bool) : Block (side n) (Square n) (Columns n) where
  A i j := matrix n (globalRow b i) j.val
  B i j := matrix n (globalRow b i) (side n + j.val)
  top col j := vector n col j.val
  bottom col j := vector n col (side n + j.val)

end Padding
end ThinMatmul
