import ThinMatmul.Universal

/-!
# Binary encodings for Appendix K

Words are naturals in a power-of-two range. Adjacent entries use
consecutive bit positions, starting at the least significant bit.
A set bit contributes one generator of the additive group. Individual
generators can include the powers of two within a residue coordinate.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind AddCommMonoid
universe u v
variable {U : Type u} {V : Type v} {s g n w : Nat}

/-- Number of width-w blocks, including a possible short final block. -/
def blocks (n w : Nat) := (n+w-1)/w

theorem blocks_bounds (n : Nat) (hw : 0 < w) :
    n ≤ blocks n w * w ∧ blocks n w * w < n+w := by
  have lo := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self (blocks n w))
  have hi := Nat.div_mul_le_self (n+w-1) w
  unfold blocks at *
  rw [Nat.succ_mul] at lo
  omega

theorem block_lt {i : Nat} (hi : i < n) (hw : 0 < w) : i/w < blocks n w :=
  (Nat.div_lt_iff_lt_mul hw).mpr (Nat.lt_of_lt_of_le hi (blocks_bounds n hw).1)

abbrev Word (n : Nat) := Fin (2^n)

/-- Extract a word starting at an arbitrary bit offset. -/
def extract (x : Word n) (offset w : Nat) : Word w :=
  ⟨x.val / 2^offset % 2^w, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem extract_bit (x : Word n) (offset : Nat) {i : Nat} (h : i < w) :
    (extract x offset w).val.testBit i = x.val.testBit (offset+i) := by
  simp [extract,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,h,Nat.add_comm i]

def join (low : Word n) (high : Word w) : Word (n+w) :=
  ⟨2^n*high.val+low.val,by
    rw [Nat.pow_add]
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left low.isLt _)
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ high.isLt)⟩

theorem join_bit (a : Word n) (b : Word w) (i : Nat) :
    (join a b).val.testBit i = if i < n then a.val.testBit i else b.val.testBit (i-n) :=
  Nat.testBit_two_pow_mul_add _ a.isLt i

/-- The tuple has no unused bits between successive lanes. -/
def pack (s : Nat) : (g : Nat) → (Fin g → Word s) → Word (g*s)
  | 0, _ => ⟨0,Nat.two_pow_pos _⟩
  | g+1, x =>
    let z := join (x 0) (pack s g (fun j => x j.succ))
    ⟨z.val,by rw [Nat.succ_mul,Nat.add_comm (g*s) s]; exact z.isLt⟩

theorem pack_bit (x : Fin g → Word s) (i : Fin g) {j : Nat} (hj : j < s) :
    (pack s g x).val.testBit (i.val*s+j) = (x i).val.testBit j := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    simp only [pack,join_bit]
    cases i using Fin.cases with
    | zero => simp [hj]
    | succ k =>
      simp only [Fin.val_succ,Nat.succ_mul]
      rw [ite_eq_right (by omega)]
      rw [show k.val*s+s+j-s = k.val*s+j by omega]
      exact ih _ k

def sum [Zero U] [Add U] : Nat → (Nat → U) → U
  | 0, _ => 0
  | k+1, f => sum k f + f k

section
variable [IntModule U]

theorem sum_congr {f h : Nat → U} (e : ∀ j < n, f j = h j) : sum n f = sum n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum,sum,ih (fun j hj => e j (by omega)),e n (by omega)]

theorem sum_zero (n : Nat) : sum n (fun _ => (0:U)) = 0 := by
  induction n <;> simp [sum, *,add_zero]

theorem sum_add (n : Nat) (f h : Nat → U) :
    sum n (fun j => f j + h j) = sum n f + sum n h := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_swap (n w : Nat) (f : Nat → Nat → U) :
    sum n (fun j => sum w (f j)) = sum w (fun k => sum n (fun j => f j k)) := by
  induction n with
  | zero => simp [sum,sum_zero]
  | succ n ih => simp only [sum,ih,sum_add]

theorem sum_single (n j : Nat) (x : U) :
    sum n (fun i => if j = i then x else 0) = if j < n then x else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,ih]; split <;> split <;> split <;> first | omega | grind

theorem sum_length (f : Nat → U) (a b : Nat) :
    sum (a+b) f = sum a f + sum b (fun i => f (a+i)) := by
  induction b with
  | zero => simp [sum,add_zero]
  | succ b ih => rw [Nat.add_succ,sum,ih,sum,add_assoc]

/-- The defining equation is required only on valid encodings. -/
structure Encoding (U : Type u) [IntModule U] (s : Nat) where
  encode : U → Word s
  weight : Nat → U
  read : ∀ a, sum s (fun j => if (encode a).val.testBit j then weight j else 0) = a

def Encoding.tuple (E : Encoding U s) (x : Fin g → U) := pack s g (E.encode ∘ x)

theorem Encoding.tuple_bit (E : Encoding U s) (x : Fin g → U) (i : Fin g)
    {j : Nat} (hj : j < s) :
    (E.tuple x).val.testBit (i.val*s+j) = (E.encode (x i)).val.testBit j :=
  pack_bit _ _ hj

end
end ThinMatmul.PackedRam
