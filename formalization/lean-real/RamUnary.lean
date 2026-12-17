import RamCell
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}

variable {X : Type} [AddCommGroup A] {l : List (Digit A)} {W : ℕ}
    {R : X → ROM} {x y : X → ℕ}


def Size (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i

theorem slice_budget (f : ℕ → ℕ) (C h : ℕ) :
    Size (C*h) f = ∑ i ∈ range C, Size h (fun j => f (i*h+j)) := by
  induction C with
  | zero => simp [Size]
  | succ C ih =>
    unfold Size at *
    rw [Nat.succ_mul,Finset.sum_range_add,Finset.sum_range_succ,ih]

theorem Size.mono {f : ℕ → ℕ} (hi : n ≤ N) (empty : ∀ i, n ≤ i → f i = 0) :
    Size N f = Size n f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hi
  have e (i : ℕ) : f (n+i) = 0 := empty _ (by omega)
  simp [Size,Finset.sum_range_add,e]

theorem mass (p q : ℕ) (l : List (Digit A)) (f : Digit A → ℕ → ℕ)
    (bound : ∀ a : Digit A, 3 + Size (Digit.span p a) (f a) ≤ 3*2^Digit.span q a) :
    3 + Size (lengthBits p l) (route p q f l) ≤ 3 * 2^lengthBits q l := by
  induction l with
  | nil => simp [Size]
  | cons a l ih =>
    rw [len_cons,len_cons,pow_add,Size,Finset.sum_range_add]
    have e : ∑ i ∈ range (Digit.span p a), route p q f (a::l) i = Size (Digit.span p a) (f a) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [route,ite_eq_left (Finset.mem_range.mp hi)]
    rw [e]
    have step (i : ℕ) : route p q f (a::l) (Digit.span p a+i) = 2^Digit.span q a * route p q f l i :=
      by simp [route]
    simp only [step,← Finset.mul_sum]
    rw [← Nat.add_assoc]
    refine (Nat.add_le_add_right (bound a) _).trans ?_
    rw [Nat.mul_comm 3 (2^_),← Nat.mul_add,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem mass_guard (a : Digit A) : 3 + Size (Digit.span 1 a) (mask a) ≤ 3*2^Digit.span 1 a := by
  unfold Size Digit.span mask
  rw [Finset.sum_eq_single_of_mem (width a.m) (Finset.mem_range.mpr (by omega)),pow_succ]
  · simp only [↓reduceIte]
    have := (width_bounds a.large).1
    have := a.large
    omega
  exact fun i _ h => ite_eq_right h

theorem sum_binary (n : ℕ) : 1 + Size n (fun j => 2^j) = 2^n := by
  induction n with
  | zero => simp [Size]
  | succ n ih => unfold Size at *;rw [Finset.sum_range_succ,← Nat.add_assoc,ih,pow_succ];omega

theorem mass_binary (p q : ℕ) (hp : p ≤ 1) (a : Digit A) :
    3 + Size (Digit.span p a) (fun i => 2^i) ≤ 3*2^Digit.span q a := by
  have e := sum_binary (Digit.span p a)
  have b : 2^Digit.span p a ≤ 2^Digit.span q a * 2 := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold Digit.span;omega)
  have two := a.within q
  have := a.large
  omega

theorem within (room : Room h C W) (fit : lengthBits 1 l ≤ C*h) (p q : ℕ)
    (u : p ≤ 1) (v : q ≤ 1) (f : Digit A → ℕ → ℕ)
    (bound : ∀ a : Digit A, 3+Size (Digit.span p a) (f a) ≤ 3*2^Digit.span q a) :
    Size (C*h) (route p q f l) < W := by
  have lo : lengthBits p l ≤ C*h := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · exact (compact_bits _).trans fit
    · exact fit
  have hi : lengthBits q l ≤ C*h := by
    rcases (show q = 0 ∨ q = 1 by omega) with rfl|rfl
    · exact (compact_bits _).trans fit
    · exact fit
  rw [Size.mono lo (route_tail p q f l)]
  have e := mass p q l f bound
  have g : 2^lengthBits q l ≤ 2^(C*h) := Nat.pow_le_pow_right (by decide) hi
  have := room.digits
  omega

def unaryCost (h : ℕ) := 1+h*10

def unary_program (room : Room h C W) (f : ℕ → ℕ) (mass : Size (C*h) f < W)
    (i : ℕ) (hi : i < C) : {p : Code // p.cost ≤ unaryCost h ∧ ∀ x < 2^h,
      p.eval W (fun _ => []) x 0 = lookup (scatterTable h C f) (i*2^h+x)} := by
  have cap : Size h (fun j => f (i*h+j)) < W := by
    rw [slice_budget] at mass
    exact (Finset.single_le_sum (f := fun u => Size h (fun j => f (u*h+j)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans_lt mass
  let term := fun (x : Fin (2^h)) j => if x.val.testBit j then f (i*h+j) else 0
  let val : Fin (2^h) → ℕ := Fin.val
  let regs : Fin (2^h) → ROM := fun _ _ => []
  have low : ∀ x : Fin (2^h), val x < W := fun x => x.isLt.trans room.unit
  have small : ∀ x, ∑ j ∈ range h, term x j < W := by
    intro x
    refine (Finset.sum_le_sum (s:=range h) ?_).trans_lt cap
    intro j _
    dsimp only [term];split <;> simp
  have one : ∀ j < h, Realizes W regs val (fun _ => 0) (fun x => term x j) 9 := by
    intro j hj
    have ok : f (i*h+j) < W :=
      (Finset.single_le_sum (f:=fun j => f (i*h+j)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj)).trans_lt cap
    exact Realizes.chosen room (Realizes.left low) low hj (Realizes.lit _ ok) (fun _ => ok)
  obtain ⟨p,cp,hp⟩ := Realizes.sum (by have := room.tiny;omega : 0 < W) small one
  refine ⟨p,cp,?_⟩
  intro x hx
  rw [scatterTable, read_cell (pair_lt hi hx),(unpair hx).1,(unpair hx).2]
  exact hp ⟨x,hx⟩

end ThinMatmul.WordRAM
