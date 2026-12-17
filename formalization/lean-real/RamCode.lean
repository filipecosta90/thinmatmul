import RamProduct

/-! Two input words, five integer arithmetic operations and addressed reads.
Working registers are private to an expression. In a call the caller evaluates
each argument once and runs the body with the resulting words. Every primitive
returns a word, including for an invalid input. A proof of Real states that
one fixed instruction list works over the entire input domain. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}


inductive Bin where
  | plus | minus | times | quot | rem
  deriving DecidableEq

def Bin.eval : Bin → ℕ → ℕ → ℕ
  | .plus => (· + ·)
  | .minus => (· - ·)
  | .times => (· * ·)
  | .quot => (· / ·)
  | .rem => (· % ·)

inductive Code where
  | literal (u : ℕ)
  | left
  | right
  | bin (op : Bin) (a b : Code)
  | fetch (table : ℕ) (a : Code)
  | call (p q body : Code)

abbrev ROM := ℕ → List ℕ

def Code.cost : Code → ℕ
  | .literal _ | .left | .right => 1
  | .bin _ a b => a.cost + b.cost + 1
  | .fetch _ a => a.cost + 2
  | .call p q b => p.cost + q.cost + b.cost + 2

def Code.eval (B : ℕ) (r : ROM) (x y : ℕ) : Code → ℕ
  | .literal a => a % B
  | .left => x % B
  | .right => y % B
  | .bin op p q => op.eval (p.eval B r x y) (q.eval B r x y) % B
  | .fetch i p => lookup (r (i % B)) (p.eval B r x y) % B
  | .call p q b => b.eval B r (p.eval B r x y) (q.eval B r x y)

structure Realizes (B : ℕ) (r : A → ROM) (x y z : A → ℕ) (k : ℕ) where
  body : Code
  size : body.cost ≤ k
  spec : ∀ a, body.eval B (r a) (x a) (y a) = z a

namespace Realizes
variable {B i j k : ℕ} {r : A → ROM} {x y p q z : A → ℕ}

def le (h : Realizes B r x y z k) (b : k ≤ m) : Realizes B r x y z m := by
  obtain ⟨c,e,g⟩ := h; exact ⟨c,e.trans b,g⟩

def eq (h : Realizes B r x y z k) (a : ∀ i, z i = p i) :
    Realizes B r x y p k := by rw [← funext a]; exact h

def lit (a : ℕ) (small : a < B) : Realizes B r x y (fun _ => a) 1 :=
  ⟨.literal a,le_rfl,fun _ => Nat.mod_eq_of_lt small⟩

def left (small : ∀ a, x a < B) : Realizes B r x y x 1 :=
  ⟨.left,le_rfl,fun i => Nat.mod_eq_of_lt (small i)⟩

def right (small : ∀ a, y a < B) : Realizes B r x y y 1 :=
  ⟨.right,le_rfl,fun i => Nat.mod_eq_of_lt (small i)⟩

def bin (op : Bin) (f : Realizes B r x y p i) (g : Realizes B r x y q j)
    (small : ∀ a, op.eval (p a) (q a) < B) :
    Realizes B r x y (fun a => op.eval (p a) (q a)) (i+j+1) := by
  obtain ⟨c,b,u⟩ := f
  obtain ⟨d,e,v⟩ := g
  refine ⟨.bin op c d,Nat.add_le_add_right (Nat.add_le_add b e) _,?_⟩
  intro a
  rw [Code.eval,u,v,Nat.mod_eq_of_lt (small a)]

def fetch (table : ℕ) (idx : table < B)
    (h : Realizes B r x y z k) (small : ∀ a, lookup (r a table) (z a) < B) :
    Realizes B r x y (fun a => lookup (r a table) (z a)) (k+2) := by
  obtain ⟨c,b,u⟩ := h
  refine ⟨.fetch table c,Nat.add_le_add_right b _,?_⟩
  intro a
  rw [Code.eval,u,Nat.mod_eq_of_lt idx,Nat.mod_eq_of_lt (small a)]

def call (f : Realizes B r x y p i) (g : Realizes B r x y q j)
    (h : Realizes B r p q z k) : Realizes B r x y z (i+j+k+2) := by
  obtain ⟨c,b,u⟩ := f
  obtain ⟨d,e,v⟩ := g
  obtain ⟨w,s,t⟩ := h
  refine ⟨.call c d w,Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add b e) s) _,?_⟩
  intro a
  rw [Code.eval,u,v,t]

def sum {f : A → ℕ → ℕ} (pos : 0 < B)
    (small : ∀ a, ∑ i ∈ range n, f a i < B)
    (step : ∀ i < n, Realizes B r x y (fun a => f a i) k) :
    Realizes B r x y (fun a => ∑ i ∈ range n, f a i) (1+n*(k+1)) := by
  induction n with
  | zero => simpa using (lit 0 pos (r:=r) (x:=x) (y:=y))
  | succ n ih =>
    simp only [Finset.sum_range_succ] at small ⊢
    have g := ih (fun a => (Nat.le_add_right _ _).trans_lt (small a))
      (fun i hi => step i (by omega))
    exact (bin .plus g (step n (by omega)) small).le (by rw [Nat.succ_mul];omega)

def slice_at {i : ℕ} (g : Realizes B r x y z k) (small : ∀ a, z a < B)
    (hp : 2^h < B) (hi : 2^(i*h) < B) :
    Realizes B r x y (fun a => slice h i (z a)) (k+4) := by
  have d := bin .quot g (lit _ hi) (fun a => (Nat.div_le_self _ _).trans_lt (small a))
  have result := bin .rem d (lit _ hp) (fun a => (slice_bound h i (z a)).trans hp)
  exact result

def scatter_at {i : ℕ} (table : List ℕ) (idx : i < B) (read : ∀ a, r a i = table)
    (g : Realizes B r x y z k) (small : ∀ a, z a < B)
    (hp : 2^h < B) (cap : 2^(C*h) < B) (room : C*2^h < B)
    (bound : ∀ a, scatter h C table (z a) < B) :
    Realizes B r x y (fun a => scatter h C table (z a)) (1+C*(k+9)) := by
  refine sum (f:=fun a t => lookup table (t*2^h + slice h t (z a))) (by omega) bound ?_
  intro t ht
  have top : t*2^h < B := (Nat.mul_le_mul_right _ ht.le).trans_lt room
  have part := slice_at (i:=t) g small hp
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ ht.le)).trans_lt cap)
  have addr := bin .plus (lit _ top) part (fun a =>
    (pair_lt ht (slice_bound h t (z a))).trans room)
  have inside (a : A) : lookup table (t*2^h+slice h t (z a)) < B := by
    refine Nat.lt_of_le_of_lt ?_ (bound a)
    exact Finset.single_le_sum (f:=fun i => lookup table (i*2^h+slice h i (z a)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
  have one := fetch i idx addr (fun a => by rw [read]; exact inside a)
  exact (one.le (by omega)).eq (fun a => by rw [read];rfl)

end Realizes
end ThinMatmul.WordRAM
