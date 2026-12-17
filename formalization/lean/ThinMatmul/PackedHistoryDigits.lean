import ThinMatmul.PackedHistoryCount
import ThinMatmul.PackedDigitDistance

/-!
Base B−2 digits of ranks. Column numbers start at zero. Within a
rank, column zero is the units digit. Within a packed integer, the
earliest batch contributes the most significant digit.
-/
namespace ThinMatmul.PackedHistory
open PackedDigit
variable {B n d m : Nat} {b : Batch} {l : List Batch}

/-- Bounded search for the smallest exponent whose power covers m. -/
def first (d m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if m ≤ d^n then first d m n else n+1

theorem first_spec (hd : 0 < d) (room : m ≤ d^n) :
    first d m n ≤ n ∧ m ≤ d^(first d m n) ∧ ∀ i < first d m n, d^i < m := by
  induction n with
  | zero => exact ⟨.refl, room, by simp [first]⟩
  | succ n ih =>
    rw [first]
    split
    · rename_i h; exact ⟨Nat.le_succ_of_le (ih h).1, (ih h).2⟩
    · rename_i h
      exact ⟨.refl, room, fun i hi =>
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right hd (Nat.le_of_lt_succ hi)) (by omega)⟩

def width (B : Nat) (b : Batch) := first (B-2) b.M b.s

theorem width_spec (hb : 4 ≤ B) (b : Batch) :
    width B b ≤ b.s ∧ b.M ≤ (B-2)^(width B b) ∧ ∀ i < width B b, (B-2)^i < b.M :=
  first_spec (by omega) (Nat.le_trans (bin_le _ _) (Nat.pow_le_pow_left (by omega) _))

theorem forced (hb : 4 ≤ B) (b : Batch) : width B b = 0 ↔ b.M = 1 := by
  obtain ⟨_, room, least⟩ := width_spec hb b
  have pos : 0 < b.M := bin_pos b.fit
  constructor
  · intro e; rw [e, Nat.pow_zero] at room; omega
  · intro e
    by_cases h : width B b = 0
    · exact h
    · have := least 0 (by omega); rw [Nat.pow_zero] at this; omega

def digit (B : Nat) (r : Rank b) (i : Nat) : Int :=
  (↑((r.val / (B-2)^i) % (B-2)) : Int) + 1

theorem allowed (hb : 4 ≤ B) (r : Rank b) (i : Nat) :
    Allowed B (digit B r i) := by
  have := Nat.mod_lt (r.val / (B-2)^i) (show 0 < B-2 by omega)
  unfold Allowed digit; omega

theorem radix_injective (hd : 0 < d) {x y : Nat} (hx : x < d^n) (hy : y < d^n)
    (h : ∀ i < n, x / d^i % d = y / d^i % d) : x = y := by
  induction n generalizing x y with
  | zero => simp only [Nat.pow_zero] at hx hy; omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx hy
    have lo := h 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at lo
    have hi : x/d = y/d := by
      apply ih ((Nat.div_lt_iff_lt_mul hd).mpr hx) ((Nat.div_lt_iff_lt_mul hd).mpr hy)
      intro i h'
      simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ'] using h (i+1) (by omega)
    rw [← Nat.mod_add_div x d, ← Nat.mod_add_div y d, hi, lo]

theorem digit_injective (hb : 4 ≤ B) {r t : Rank b}
    (eq : ∀ i < width B b, digit B r i = digit B t i) : r = t := by
  have room := (width_spec hb b).2.1
  apply Fin.ext
  apply radix_injective (by omega) (Nat.lt_of_lt_of_le r.isLt room)
    (Nat.lt_of_lt_of_le t.isLt room)
  intro i hi
  have e := eq i hi
  unfold digit at e; omega

abbrev Columns := Fin 3 → Nat → List Int

def empty : Columns := fun _ _ => []

def chunk (B : Nat) (r : Rank b) : Columns :=
  fun a i => if a = b.held ∧ i < width B b then [digit B r i] else []

def push (B : Nat) (p : Columns) (r : Rank b) : Columns :=
  fun a i => p a i ++ chunk B r a i

def stream (B : Nat) : {l : List Batch} → History l → Columns
  | [], _ => empty
  | _::_, (r, x) => fun a i => chunk B r a i ++ stream B x a i

/-- The column lengths are public. -/
def lengths (B : Nat) (l : List Batch) (a : Fin 3) (i : Nat) :=
  l.countP fun b => decide (a = b.held ∧ i < width B b)

theorem stream_length (B : Nat) (x : History l) (a : Fin 3) (i : Nat) :
    (stream B x a i).length = lengths B l a i := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨r, x⟩ := x
    unfold lengths at *
    rw [stream, List.length_append, ih, List.countP_cons]
    by_cases h : a = b.held ∧ i < width B b <;>
      simp [chunk, h, Nat.add_comm]

theorem stream_allowed (hb : 4 ≤ B) (x : History l) (a : Fin 3) (i : Nat) :
    ∀ v ∈ stream B x a i, Allowed B v := by
  induction l with
  | nil => simp [stream, empty]
  | cons b l ih =>
    obtain ⟨r, x⟩ := x
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · unfold chunk at h
      split at h
      · obtain rfl := List.mem_singleton.mp h; exact allowed hb _ _
      · simp at h
    · exact ih x _ h

theorem stream_bounds (hb : 4 ≤ B) (x : History l) (a : Fin 3) (i : Nat) :
    0 ≤ value B (stream B x a i) ∧ value B (stream B x a i) < (B:Int)^lengths B l a i := by
  rw [← stream_length B x]
  exact suffix_bounds (by omega) _ (stream_allowed hb x a i)

theorem value_append (B : Int) (u v : List Int) :
    value B (u ++ v) = value B u * B^v.length + value B v := by
  induction u with
  | nil => simp [value]
  | cons a u ih =>
    rw [List.cons_append, value, List.length_append, Int.pow_add, ih, value,
      Int.add_mul, Int.mul_assoc, Int.add_assoc]

end ThinMatmul.PackedHistory
