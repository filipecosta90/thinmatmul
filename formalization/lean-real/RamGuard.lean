import RamDigits

/-! The same unary-table compiler inserts the guard bits, removes them,
and scatters every threshold bit into a disjoint mask specifying the
modulus to subtract at that position. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]


def route (p q : ℕ) (f : Digit A → ℕ → ℕ) : List (Digit A) → ℕ → ℕ
  | [],_ => 0
  | a::l,i => if i < Digit.span p a then f a i
              else 2^Digit.span q a * route p q f l (i-Digit.span p a)

theorem scan_route (p q : ℕ) (f : Digit A → ℕ → ℕ) (g : Digit A → ℕ)
    (l : List (Digit A)) (small : ∀ a ∈ l, g a < 2^Digit.span p a) :
    scan (lengthBits p l) (route p q f l) (package p g l) =
    package q (fun a => scan (Digit.span p a) (f a) (g a)) l := by
  induction l with
  | nil => simp [scan,package]
  | cons a l ih =>
    rw [len_cons,package,package,scan_split _ _ (small a (by simp)),add_comm,
      ← ih (fun b h => small b (by simp [h]))]
    have lo : scan (Digit.span p a) (route p q f (a::l)) (g a) =
        scan (Digit.span p a) (f a) (g a) :=
      scan_congr _ (fun i hi => by rw [route,ite_eq_left hi])
    rw [lo]
    congr 1
    unfold scan
    simp only [route,Nat.not_lt.mpr (Nat.le_add_right _ _),↓reduceIte,
      Nat.add_sub_cancel_left,Finset.mul_sum,mul_ite,mul_zero]

theorem binary_value (x : ℕ) :
    scan n (fun j => 2^j) x = x % 2^n := by
  induction n with
  | zero => simp [scan,Nat.mod_one]
  | succ n ih =>
    unfold scan at *
    rw [Finset.sum_range_succ,ih,Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (x/2^n) (by decide : 0 < 2)
    rcases (show x/2^n%2 = 0 ∨ x/2^n%2 = 1 by omega) with h | h <;> simp [h]

def reformat (p q h C : ℕ) (l : List (Digit A)) :=
  scatterTable h C (route p q (fun _ j => 2^j) l)

theorem convert (p q : ℕ) (x : A) (l : List (Digit A)) (fit : lengthBits p l ≤ C*h) :
    scatter h C (reformat p q h C l) (load p x l) = load q x l := by
  rw [reformat,scatter_eq _ (load_bound ..) fit,← package_load,← package_load,
    scan_route _ _ _ _ _ (fun a _ => a.value_bound p x)]
  apply package_ext
  intro a _
  rw [binary_value,Nat.mod_eq_of_lt (a.value_bound p x)]

def offset (a : Digit A) := 2^width a.m - a.m

def mask (a : Digit A) (i : ℕ) := if i = width a.m then a.m else 0

def correction (h C : ℕ) (l : List (Digit A)) := scatterTable h C (route 1 1 mask l)

theorem flag (a : Digit A) (x : ℕ) (hi : x < 2*a.m) :
    let z := x + offset a
    z < 2^Digit.span 1 a ∧
    scan (Digit.span 1 a) (mask a) z = x - x % a.m := by
  have cap := (width_bounds a.large).1
  unfold mask
  dsimp only [Digit.span,offset]
  rw [Nat.pow_succ,scan_single _ _ _ (Nat.lt_succ_self _)]
  refine ⟨by omega,?_⟩
  by_cases h : x < a.m
  · rw [Nat.testBit_lt_two_pow (by omega : x+(2^width a.m-a.m) < 2^width a.m),
      Nat.mod_eq_of_lt h];simp
  have g : x+(2^width a.m-a.m) = 2^width a.m * 1 + (x-a.m) := by omega
  rw [g,Nat.testBit_two_pow_mul_add _ (by omega : x-a.m < 2^width a.m),
    Nat.mod_eq_sub_mod (show x ≥ a.m by omega),Nat.mod_eq_of_lt (by omega : x-a.m < a.m)]
  simp
  omega

def normalize (h C : ℕ) (T : List ℕ) (threshold x : ℕ) :=
  x - scatter h C T (x + threshold)

theorem normalized (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h)
    (f : Digit A → ℕ) (small : ∀ a ∈ l, f a < 2*a.m) :
    normalize h C (correction h C l) (package 1 offset l) (package 1 f l) =
      package 1 (fun a => f a % a.m) l := by
  have cap : ∀ a ∈ l, f a + offset a < 2^Digit.span 1 a :=
    fun a ha => (flag a (f a) (small a ha)).1
  rw [normalize,correction,← package_add,scatter_eq _ (package_bound _ _ _ cap) fit,
    scan_route _ _ _ _ _ cap]
  have eq : package 1 (fun a => scan (Digit.span 1 a) (mask a) (f a + offset a))
      l + package 1 (fun a => f a % a.m) l = package 1 f l := by
    rw [← package_add]
    apply package_ext
    intro a ha
    rw [(flag a _ (small a ha)).2,Nat.sub_add_cancel (Nat.mod_le _ _)]
  omega

structure ALU where
  h : ℕ
  C : ℕ
  moduli : ℕ
  threshold : ℕ
  table : List ℕ

def alu (h C : ℕ) (l : List (Digit A)) : ALU :=
  ⟨h,C,package 1 Digit.m l,package 1 offset l,correction h C l⟩

def ALU.apply (a : ALU) (sub : Bool) (x y : ℕ) :=
  normalize a.h a.C a.table a.threshold (x + if sub then a.moduli-y else y)

theorem alu_ok (l : List (Digit A)) (fit : lengthBits 1 l ≤ C*h)
    (sub : Bool) (x y : A) :
    (alu h C l).apply sub (load 1 x l) (load 1 y l) =
    load 1 (if sub then x-y else x+y) l := by
  dsimp only [ALU.apply,alu]
  rw [← package_load,← package_load,← package_load]
  cases sub
  · simp only [Bool.false_eq_true,↓reduceIte,← package_add]
    rw [normalized _ fit]
    · exact package_ext _ _ (fun a _ => (a.add x y).symm)
    intro a _
    have := a.small x
    have := a.small y
    omega
  · simp only [↓reduceIte]
    rw [← package_sub _ _ _ _ (fun a _ => (a.small y).le),← package_add,
      normalized _ fit]
    · exact package_ext _ _ (fun a _ => (a.sub x y).symm)
    intro a _
    have := a.small x
    omega

end ThinMatmul.WordRAM
