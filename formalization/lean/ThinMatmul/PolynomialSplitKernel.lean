import ThinMatmul.PolynomialSplitBase

/-!
The shifted sum and its integral coordinate changes. At each step,
the first r coefficients lift part of the quotient. The remaining
coefficients in the first row determine a unique consecutive pair.
-/
namespace ThinMatmul.PolynomialSplit
open Lean.Grind AddCommGroup AddCommMonoid
universe v
variable {K : Type v} [AddCommGroup K] {n b r m t : Nat}

/-- Horner form of the sum of rows multiplied by successive powers of z^r. -/
def combine (r : Nat) : (n : Nat) → Rows K (n+1) → Poly K
  | 0, x => x 0
  | n+1, x => x 0 + shift r (combine r n (tail x))

/-- Input coordinates consist of a quotient q and consecutive pairs g.
At a step, g₀ contributes (-z^r g₀,g₀) to rows 0,1. -/
def merge (r : Nat) : (n : Nat) → Poly K → Rows K n → Rows K (n+1)
  | 0, q, _ => first 0 q
  | n+1, q, g => cons (low r q - shift r (g 0))
      (first n (g 0) + merge r n (drop r q) (tail g))

/-- Recover the consecutive pair coordinates. -/
def coords (r : Nat) : (n : Nat) → Rows K (n+1) → Rows K n
  | 0, _ => 0
  | n+1, x =>
    let z := -drop r (x 0)
    cons z (coords r n (tail x - first n z))

theorem combine_zero (r n : Nat) : combine r n (0 : Rows K (n+1)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tail (0 : Rows K (n+2)) = 0 := rfl
    rw [combine, h, ih, shift_zero, add_zero]
    rfl

theorem combine_first (r n : Nat) (f : Poly K) : combine r n (first n f) = f := by
  cases n with
  | zero => rfl
  | succ n => simp [combine, first, combine_zero, add_zero]

theorem combine_add (r n : Nat) (x y : Rows K (n+1)) :
    combine r n (x+y) = combine r n x + combine r n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tail (x+y) = tail x + tail y := rfl
    simp only [combine, add_at, h, ih, shift_add]
    exact add_pair _ _ _ _

theorem combine_sub (r n : Nat) (x y : Rows K (n+1)) :
    combine r n (x-y) = combine r n x - combine r n y := by
  apply (add_left_inj (combine r n y)).mp
  rw [← combine_add, sub_add_cancel, sub_add_cancel]

theorem combine_shift (r n t : Nat) (x : Rows K (n+1)) :
    combine r n (shiftRows t x) = shift t (combine r n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tail (shiftRows t x) = shiftRows t (tail x) := rfl
    rw [combine, h, ih, shift_comm, combine, shift_add]
    rfl

theorem merge_add (r n : Nat) (q s : Poly K) (g h : Rows K n) :
    merge r n (q+s) (g+h) = merge r n q g + merge r n s h := by
  induction n generalizing q s with
  | zero => exact first_add _ _ _
  | succ n ih =>
    have ht : tail (g+h) = tail g + tail h := rfl
    simp only [merge, low_add, add_at, shift_add, sub_pair, first_add, drop_add, ht, ih]
    rw [add_pair (first n (g 0)), cons_add]

theorem combine_merge (r n : Nat) (q : Poly K) (g : Rows K n) :
    combine r n (merge r n q g) = q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [merge, combine, cons_zero, tail_cons, combine_add, combine_first, ih,
      shift_add, ← add_assoc, sub_add_cancel, low_drop]

theorem coords_merge (r n : Nat) (q : Poly K) (g : Rows K n) :
    coords r n (merge r n q g) = g := by
  induction n generalizing q with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    simp only [merge, coords, cons_zero, tail_cons, drop_sub, drop_low,
      drop_shift, sub_eq_add_neg (0 : Poly K), zero_add, neg_neg]
    rw [add_comm (first n _), add_sub_cancel, ih, cons_eta]

theorem merge_coords (r n : Nat) (x : Rows K (n+1)) :
    merge r n (combine r n x) (coords r n x) = x := by
  induction n with
  | zero =>
    rw [merge, combine, first]
    have : (0 : Rows K 0) = tail x := funext fun i => Fin.elim0 i
    rw [this, cons_eta]
  | succ n ih =>
    have hneg : shift r (-drop r (x 0)) = -shift r (drop r (x 0)) := by
      funext i
      simp only [shift, neg_at]
      split <;> simp [neg_zero]
    have htail : drop r (combine r (n+1) x) =
        combine r n (tail x - first n (-drop r (x 0))) := by
      rw [combine, drop_add, drop_shift, combine_sub, combine_first,
        sub_eq_add_neg, neg_neg, add_comm]
    simp only [merge, coords, cons_zero, tail_cons, hneg, htail, ih]
    rw [add_comm (first n _), sub_add_cancel]
    rw [combine, low_add, low_shift, add_zero, sub_eq_add_neg, neg_neg, low_drop, cons_eta]

theorem coords_add (r n : Nat) (x y : Rows K (n+1)) :
    coords r n (x+y) = coords r n x + coords r n y := by
  have h := coords_merge r n (combine r n x + combine r n y) (coords r n x + coords r n y)
  rwa [merge_add, merge_coords, merge_coords] at h

theorem short_combine {x : Rows K (n+1)} (hx : Fits (b+r) x) :
    Short (b+(n+1)*r) (combine r n x) := by
  induction n with
  | zero => simpa [combine] using hx 0
  | succ n ih =>
    rw [combine, Nat.succ_mul, ← Nat.add_assoc]
    exact ((hx 0).mono (by omega)).add ((ih hx.tail).shifted (Nat.le_refl r))

theorem fits_merge {q : Poly K} {g : Rows K n}
    (hq : Short (b+(n+1)*r) q) (hg : Fits b g) : Fits (b+r) (merge r n q g) := by
  induction n generalizing q with
  | zero =>
    rw [merge]
    exact fits_first _ (by simpa using hq)
  | succ n ih =>
    rw [merge]
    rw [Nat.succ_mul, ← Nat.add_assoc] at hq
    refine fits_cons (((short_low r q).mono (by omega)).sub ((hg 0).shifted (Nat.le_refl r))) ?_
    exact (fits_first _ ((hg 0).mono (by omega))).add (ih hq.dropped hg.tail)

theorem fits_coords {x : Rows K (n+1)} (hx : Fits (b+r) x) :
    Fits b (coords r n x) := by
  induction n with
  | zero => exact fits_zero _ _
  | succ n ih =>
    have hz := (hx 0).dropped.neg
    exact fits_cons hz (ih (hx.tail.sub (fits_first _ (hz.mono (by omega)))))

theorem kernel_shift (r n t : Nat) (g : Rows K n) :
    shiftRows t (merge r n 0 g) = merge r n 0 (shiftRows t g) := by
  induction n with
  | zero => simp [merge, shiftRows_first]
  | succ n ih =>
    have h : tail (shiftRows t g) = shiftRows t (tail g) := rfl
    rw [merge, merge, shiftRows_cons, shift_sub, low_zero, shift_zero, shift_comm,
      shiftRows_add, shiftRows_first, drop_zero, h, ih]
    rfl

/-- The consecutive pairs are an integral basis of the kernel. -/
theorem kernel_iff (r n : Nat) (x : Rows K (n+1)) :
    combine r n x = 0 ↔ ∃ g, merge r n 0 g = x ∧ ∀ h, merge r n 0 h = x → h = g := by
  constructor
  · intro h
    refine ⟨coords r n x, h ▸ merge_coords r n x, ?_⟩
    intro g hg
    rw [← hg, coords_merge]
  · rintro ⟨g, rfl, _⟩
    exact combine_merge _ _ _ _

/-- The only off-diagonal input to the kernel coordinates is the quotient. -/
theorem coords_shift (r n t : Nat) (q : Poly K) (g : Rows K n) :
    coords r n (shiftRows t (merge r n q g)) =
      shiftRows t g + coords r n (shiftRows t (merge r n q 0)) := by
  have h : merge r n q g = merge r n 0 g + merge r n q 0 := by
    rw [← merge_add, zero_add, add_zero]
  rw [h, shiftRows_add, kernel_shift, coords_add, coords_merge]

end ThinMatmul.PolynomialSplit
