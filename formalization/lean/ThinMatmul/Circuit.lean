import Std

/-!
A circuit has a finite list of bilinear products. Each uses separate linear
expressions on the two inputs. The output expressions can read any product
many times at no extra multiplication cost. The restricted language of
linear expressions (input, zero, sum, difference) suffices for Proposition 2.1.
-/

namespace ThinMatmul
open Lean.Grind

universe u

/-- Repetition is harmless. Every occurrence is charged, so even an
enumeration with repetitions gives a genuine upper bound. -/
structure Schedule (ι : Type) where
  entries : List ι
  covers : ∀ i, i ∈ entries

namespace Schedule
variable {ι κ : Type}

def size (s : Schedule ι) := s.entries.length

def total (s : Schedule ι) (cost : ι → Nat) : Nat :=
  (s.entries.map cost).sum

def bits : Schedule Bool :=
  ⟨[false, true], by intro b; cases b <;> simp⟩

def fin (n : Nat) : Schedule (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

def pair (s : Schedule ι) (t : Schedule κ) : Schedule (ι × κ) where
  entries := s.entries.flatMap (fun a => t.entries.map (fun b => (a, b)))
  covers
    | (a,b) => List.mem_flatMap.mpr ⟨a, s.covers a, List.mem_map.mpr ⟨b, t.covers b, rfl⟩⟩

def either (s : Schedule ι) (t : Schedule κ) : Schedule (ι ⊕ κ) where
  entries := s.entries.map Sum.inl ++ t.entries.map Sum.inr
  covers
    | .inl a => List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a, s.covers a, rfl⟩))
    | .inr b => List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b, t.covers b, rfl⟩))

@[simp] theorem size_bits : bits.size = 2 := rfl
@[simp] theorem size_fin (n : Nat) : (fin n).size = n := List.length_finRange

@[simp] theorem size_pair (s : Schedule ι) (t : Schedule κ) :
    (s.pair t).size = s.size * t.size := by
  simp [size, pair, List.length_flatMap, List.map_const', List.sum_replicate_nat]

@[simp] theorem size_either (s : Schedule ι) (t : Schedule κ) :
    (s.either t).size = s.size + t.size := by
  simp [size, either]

theorem total_le (s : Schedule ι) (f : ι → Nat) {k : Nat}
    (h : ∀ i, f i ≤ k) : s.total f ≤ s.size * k := by
  unfold total size
  induction s.entries with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := h a
    omega

theorem total_either (s : Schedule ι) (t : Schedule κ) (f : ι ⊕ κ → Nat) :
    (s.either t).total f =
      s.total (fun a => f (.inl a)) + t.total (fun b => f (.inr b)) := by
  simp [total, either, List.sum_append, Function.comp_def]

theorem total_pair (s : Schedule ι) (t : Schedule κ) (f : ι × κ → Nat) :
    (s.pair t).total f = s.total (fun a => t.total (fun b => f (a,b))) := by
  unfold total pair
  dsimp
  induction s.entries with
  | nil => simp
  | cons a l ih => simp [List.sum_append, ih, Function.comp_def]

end Schedule

/-- An expression tree. Repeated summands are charged at each use. -/
inductive Form (ι : Type)
  | zero
  | read (i : ι)
  | add (x y : Form ι)
  | sub (x y : Form ι)

namespace Form
variable {ι κ : Type} {R : Type u}

def eval [CommRing R] (v : ι → R) : Form ι → R
  | .zero => 0
  | .read i => v i
  | .add x y => x.eval v + y.eval v
  | .sub x y => x.eval v - y.eval v

def cost : Form ι → Nat
  | .zero | .read _ => 0
  | .add x y | .sub x y => x.cost + y.cost + 1

def sum (l : List κ) (f : κ → Form ι) : Form ι :=
  l.foldr (fun k t => (f k).add t) .zero

theorem eval_sum [CommRing R] (v : ι → R) (l : List κ) (f : κ → Form ι) :
    (sum l f).eval v = (l.map (fun k => (f k).eval v)).sum := by
  unfold sum
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.foldr_cons, eval, List.map_cons, List.sum_cons, ih]

theorem cost_sum_le (l : List κ) (f : κ → Form ι) {m : Nat}
    (h : ∀ k, (f k).cost ≤ m) :
    (sum l f).cost ≤ l.length * (m+1) := by
  unfold sum
  induction l with
  | nil => simp [cost]
  | cons k l ih =>
    simp only [List.foldr_cons, cost, List.length_cons, Nat.succ_mul]
    have := h k
    omega

end Form

/-- The choice of ring is independent of the program. Every multiplication
is between a left input form and a right input form. -/
structure Circuit (L R O : Type) where
  Wire : Type
  gates : Schedule Wire
  outputs : Schedule O
  left : Wire → Form L
  right : Wire → Form R
  decode : O → Form Wire

namespace Circuit
variable {L R O : Type} {K : Type u}

def eval [CommRing K] (C : Circuit L R O) (x : L → K) (y : R → K) (o : O) : K :=
  (C.decode o).eval (fun i => (C.left i).eval x * (C.right i).eval y)

def products (C : Circuit L R O) := C.gates.size

def work (C : Circuit L R O) :=
  C.products + C.gates.total (fun i => (C.left i).cost + (C.right i).cost) +
    C.outputs.total (fun o => (C.decode o).cost)

end Circuit

end ThinMatmul
