import ThinMatmul.Circuit

/-! One shared layer for a matrix-vector product and a transposed one. -/

namespace ThinMatmul
open Lean.Grind

universe u

variable {K : Type u} [CommRing K]

def dot {s : Nat} (u v : Fin s → K) :=
  ((List.finRange s).map (fun j => u j * v j)).sum

theorem dot_add {s : Nat} (u v w : Fin s → K) :
    dot (fun j => u j + v j) w = dot u w + dot v w := by
  unfold dot
  induction List.finRange s with
  | nil => simp; grind
  | cons j l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    grind

/-- The same unwanted coordinate occurs in every summand. -/
private theorem correct_sum {ι : Type} (l : List ι) (m v : ι → K) (a : K) :
    (l.map (fun i => m i * (v i + a))).sum - (l.map m).sum * a =
      (l.map (fun i => m i * v i)).sum := by
  induction l with
  | nil => simp; grind
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    grind

/-- Inputs to one call, allowed to be linear expressions in larger inputs. -/
structure Joint (s : Nat) (L R : Type) where
  M : Fin s → Fin s → Form L
  a : Fin s → Form R
  b : Fin s → Form R

namespace Joint

variable {s : Nat} {L R W : Type}

/-- The first summand indexes shared products. The second indexes
row corrections (false) and column corrections (true). -/
abbrev Gate (s : Nat) := (Fin s × Fin s) ⊕ (Bool × Fin s)

def gates (s : Nat) : Schedule (Gate s) :=
  open Schedule in ((fin s).pair (fin s)).either (bits.pair (fin s))

@[simp] theorem size_gates (s : Nat) : (gates s).size = s*s + 2*s := by
  simp [gates]

def left (q : Joint s L R) : Gate s → Form L
  | .inl (i,j) => q.M i j
  | .inr (false,i) => Form.sum (List.finRange s) (q.M i)
  | .inr (true,j) => Form.sum (List.finRange s) (fun i => q.M i j)

def right (q : Joint s L R) : Gate s → Form R
  | .inl (i,j) => .add (q.a j) (q.b i)
  | .inr (false,i) => q.b i
  | .inr (true,j) => q.a j

/-- The caller supplies the names of this call's product wires. -/
def forward (wire : Gate s → W) (i : Fin s) : Form W :=
  .sub (Form.sum (List.finRange s) (fun j => .read (wire (.inl (i,j)))))
    (.read (wire (.inr (false,i))))

def backward (wire : Gate s → W) (j : Fin s) : Form W :=
  .sub (Form.sum (List.finRange s) (fun i => .read (wire (.inl (i,j)))))
    (.read (wire (.inr (true,j))))

variable (q : Joint s L R) (x : L → K) (y : R → K)
    (wire : Gate s → W) (p : W → K)
    (hp : ∀ g, p (wire g) = (q.left g).eval x * (q.right g).eval y)

include hp in
theorem forward_eval (i : Fin s) :
    (forward wire i).eval p =
    dot (fun j => (q.M i j).eval x) (fun j => (q.a j).eval y) := by
  simp only [forward, Form.eval, Form.eval_sum, hp, left, right]
  exact correct_sum (List.finRange s) (fun j => (q.M i j).eval x)
    (fun j => (q.a j).eval y) ((q.b i).eval y)

include hp in
theorem backward_eval (j : Fin s) :
    (backward wire j).eval p =
    dot (fun i => (q.M i j).eval x) (fun i => (q.b i).eval y) := by
  simp only [backward, Form.eval, Form.eval_sum, hp, left, right]
  have swap (i : Fin s) : (q.a j).eval y + (q.b i).eval y =
      (q.b i).eval y + (q.a j).eval y := by grind
  simp only [swap]
  exact correct_sum (List.finRange s) (fun i => (q.M i j).eval x)
    (fun i => (q.b i).eval y) ((q.a j).eval y)

theorem forward_cost (i : Fin s) : (forward wire i).cost ≤ s + 1 := by
  simp only [forward, Form.cost, Nat.add_zero]
  apply Nat.add_le_add_right
  simpa using Form.cost_sum_le (List.finRange s)
    (fun j => Form.read (wire (.inl (i,j)))) (m := 0) (fun _ => Nat.le_refl _)

theorem backward_cost (j : Fin s) : (backward wire j).cost ≤ s + 1 := by
  simp only [backward, Form.cost, Nat.add_zero]
  apply Nat.add_le_add_right
  simpa using Form.cost_sum_le (List.finRange s)
    (fun i => Form.read (wire (.inl (i,j)))) (m := 0) (fun _ => Nat.le_refl _)

/-- Each matrix entry can be a sum of two inputs. The two vectors use
only reads or zeros. The complete input layer costs at most 6 s². -/
theorem input_cost (hm : ∀ i j, (q.M i j).cost ≤ 1)
    (ha : ∀ i, (q.a i).cost = 0) (hb : ∀ i, (q.b i).cost = 0) :
    (gates s).total (fun g => (q.left g).cost + (q.right g).cost) ≤ 6*(s*s) := by
  unfold gates
  rw [Schedule.total_either]
  refine Nat.le_trans (Nat.add_le_add
    (Schedule.total_le _ _ (k := 2) ?_)
    (Schedule.total_le _ _ (k := s*2) ?_)) ?_
  · rintro ⟨i,j⟩
    simp only [left, right, Form.cost, ha, hb]
    have := hm i j
    omega
  · rintro ⟨b,i⟩
    cases b with
    | false =>
      simp only [left, right, hb, Nat.add_zero]
      simpa using Form.cost_sum_le (List.finRange s) (q.M i) (hm i)
    | true =>
      simp only [left, right, ha, Nat.add_zero]
      simpa using Form.cost_sum_le (List.finRange s) (fun j => q.M j i) (fun j => hm j i)
  · simp only [Schedule.size_pair, Schedule.size_bits, Schedule.size_fin]
    exact Nat.le_of_eq (by grind)

end Joint
end ThinMatmul
