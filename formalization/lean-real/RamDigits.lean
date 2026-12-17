import RamBits

/-! Each entry has fixed cyclic coordinates. Besides the compact format used
for input and output we keep a single extra bit per coordinate inside the
arithmetic unit. No field multiplication occurs in its addition path. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]


structure Digit (A : Type) [AddCommGroup A] where
  m : ℕ
  large : 2 ≤ m
  get : A →+ ZMod m
  base : A

namespace Digit

variable (a : Digit A)

theorem positive : 0 < a.m := Nat.lt_of_lt_of_le (by decide) a.large

def val (u : A) := (a.get u).val

theorem small (u : A) : a.val u < a.m := by
  let : NeZero a.m := ⟨a.positive.ne'⟩
  exact ZMod.val_lt _

@[simp] theorem zero : a.val 0 = 0 := by simp [val]

theorem add (u v : A) : a.val (u+v) = (a.val u + a.val v) % a.m := by
  let : NeZero a.m := ⟨a.positive.ne'⟩
  simp only [val,map_add,ZMod.val_add]

theorem sub (u v : A) : a.val (u-v) = (a.val u + (a.m - a.val v)) % a.m := by
  let : NeZero a.m := ⟨a.positive.ne'⟩
  have h : (↑(a.val u + (a.m-a.val v)) : ZMod a.m) = a.get (u-v) := by
    rw [Nat.cast_add,Nat.cast_sub (a.small v).le,ZMod.natCast_self,map_sub]
    simp [val,sub_eq_add_neg]
  exact (congrArg ZMod.val h).symm.trans (ZMod.val_natCast ..)

def span (p : ℕ) (a : Digit A) := width a.m + p

theorem span_pos (p : ℕ) : 0 < span p a := by unfold span PackedRam.width; omega

theorem within (p : ℕ) : a.m ≤ 2^span p a :=
  (width_bounds a.large).1.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

theorem value_bound (p : ℕ) (x : A) : a.val x < 2^span p a :=
  (a.small _).trans_le (a.within p)

end Digit

def lengthBits (p : ℕ) (l : List (Digit A)) := (l.map (Digit.span p)).sum

@[simp] theorem len_nil (p : ℕ) : lengthBits p ([] : List (Digit A)) = 0 := rfl

@[simp] theorem len_cons (p : ℕ) (a : Digit A) (l : List (Digit A)) :
    lengthBits p (a::l) = Digit.span p a + lengthBits p l := by simp [lengthBits]

theorem len_bound (l : List (Digit A)) :
    l.length ≤ lengthBits 0 l ∧ lengthBits 1 l ≤ 2 * lengthBits 0 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have pos := a.span_pos 0
    rw [List.length_cons,len_cons,len_cons]
    unfold Digit.span at *
    omega

def load (p : ℕ) (x : A) : List (Digit A) → ℕ
  | [] => 0
  | a::l => 2^Digit.span p a * load p x l + a.val x

@[simp] theorem load_zero (p : ℕ) (l : List (Digit A)) : load p 0 l = 0 := by
  induction l <;> simp [load, *]

theorem load_bound (p : ℕ) (x : A) (l : List (Digit A)) : load p x l < 2^lengthBits p l := by
  induction l with
  | nil => simp [load]
  | cons a l ih =>
    rw [load,len_cons,pow_add]
    exact (Nat.add_lt_add_left (a.value_bound p x) _).trans_le
      (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ ih)

def package (p : ℕ) (f : Digit A → ℕ) : List (Digit A) → ℕ
  | [] => 0
  | a::l => 2^Digit.span p a * package p f l + f a

theorem package_bound (p : ℕ) (f : Digit A → ℕ) (l : List (Digit A))
    (size : ∀ a ∈ l, f a < 2^Digit.span p a) : package p f l < 2^lengthBits p l := by
  induction l with
  | nil => simp [package]
  | cons a l ih =>
    rw [package,len_cons,pow_add]
    exact (Nat.add_lt_add_left (size a (by simp)) _).trans_le
      (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ (ih (fun b h => size b (by simp [h]))))

theorem package_load (p : ℕ) (x : A) (l : List (Digit A)) :
    package p (fun a => a.val x) l = load p x l := by
  induction l <;> simp [load,package, *]

theorem package_add (p : ℕ) (f g : Digit A → ℕ) (l : List (Digit A)) :
    package p (fun a => f a + g a) l = package p f l + package p g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [package,package,package,ih,mul_add];omega

theorem package_sub (p : ℕ) (f g : Digit A → ℕ) (l : List (Digit A))
    (nonneg : ∀ a ∈ l, g a ≤ f a) :
    package p (fun a => f a - g a) l = package p f l - package p g l := by
  have eq : package p (fun a => f a - g a) l + package p g l = package p f l := by
    rw [← package_add]
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [package,package,Nat.sub_add_cancel (nonneg a (by simp)),ih (fun b hb => nonneg b (by simp [hb]))]
  omega

theorem package_ext (p : ℕ) {f g : Digit A → ℕ} (l : List (Digit A))
    (e : ∀ a ∈ l, f a = g a) : package p f l = package p g l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [package,package,e a (by simp),ih (fun b h => e b (by simp [h]))]

end ThinMatmul.WordRAM
