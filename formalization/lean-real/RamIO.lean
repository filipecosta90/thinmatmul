import RamMachine

/-! Row-major payloads. Each memory cell contains g adjoining scalar
fields with no row alignment. Reading any interval of at most g fields
uses a pair of cell accesses, a shift, and a mask. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}

open Straight
variable {I J O : Type} {a b c W : ℕ} {l : List (Digit A)} {p : Chip C}
open scoped Classical
noncomputable section

def stream (s g n : ℕ) (f : ℕ → ℕ) : List ℕ :=
  tabulate (blocks n g) fun i => strands s (List.ofFn (fun j : Fin g => f (i*g+j.val)))

def Fields (s g : ℕ) (T : List ℕ) (f : ℕ → ℕ) :=
  ∀ i, lookup T i < 2^(g*s) ∧
    ∀ k < g, ∀ j < s, (lookup T i).testBit (k*s+j) = (f (i*g+k)).testBit j

theorem strands_fit (x : Fin g → ℕ) (size : ∀ i, x i < 2^s) :
    strands s (List.ofFn x) < 2^(g*s) := by
  induction g with
  | zero => simp [strands]
  | succ g ih =>
    rw [List.ofFn_succ,strands,Nat.succ_mul,add_comm (g*s),pow_add]
    exact (Nat.add_lt_add_left (size 0) _).trans_le
      (by rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ (ih _ fun k => size k.succ))

theorem strands_bit (x : Fin g → ℕ) (size : ∀ i, x i < 2^s)
    (i : Fin g) {j : ℕ} (hj : j < s) :
    (strands s (List.ofFn x)).testBit (i.val*s+j) = (x i).testBit j := by
  induction g with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    rw [List.ofFn_succ,strands,Nat.testBit_two_pow_mul_add _ (size 0)]
    cases i using Fin.cases with
    | zero => simp [hj]
    | succ i =>
      rw [Fin.val_succ,Nat.succ_mul,ite_eq_right (by omega),
        show i.val*s+s+j-s = i.val*s+j by omega]
      exact ih _ (fun k => size k.succ) _

theorem digit_ext (hs : 0 < s) (x y : ℕ) (hx : x < 2^(g*s)) (hy : y < 2^(g*s))
    (eq : ∀ k < g, ∀ j < s, x.testBit (k*s+j) = y.testBit (k*s+j)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases good : i < g*s
  · have e := eq (i/s) ((Nat.div_lt_iff_lt_mul hs).mpr good) (i%s) (Nat.mod_lt _ hs)
    rw [PackedRam.index_split] at e
    exact e
  have sz : 2^(g*s) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (hx.trans_le sz),Nat.testBit_lt_two_pow (hy.trans_le sz)]

theorem past {T : List ℕ} {i : ℕ} (h : T.length ≤ i) : lookup T i = 0 := by
  simp [lookup,List.getElem?_eq_none h]

theorem fields_stream (hg : 0 < g) (f : ℕ → ℕ) (size : ∀ i, f i < 2^s)
    (tail : ∀ i, n ≤ i → f i = 0) : Fields s g (stream s g n f) f := by
  intro i
  by_cases hi : i < blocks n g
  · rw [stream,read_cell hi]
    exact ⟨strands_fit _ (fun k => size _),
      fun k hk j hj => strands_bit _ (fun _ => size _) ⟨k,hk⟩ hj⟩
  rw [past (by simp [stream];omega)]
  refine ⟨Nat.two_pow_pos _,?_⟩
  intro k hk j hj
  have e := (blocks_bounds n hg).1.trans (Nat.mul_le_mul_right g (not_lt.mp hi))
  simp [tail _ (by omega : n ≤ i*g+k)]

def extract (s g : ℕ) (T : List ℕ) (off k : ℕ) :=
  (2^(g*s)*lookup T (off/g+1)+lookup T (off/g))/2^((off%g)*s)%2^(k*s)

theorem extract_fit (g : ℕ) (T : List ℕ) (off k : ℕ) :
    extract s g T off k < 2^(k*s) := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem extract_bit {f : ℕ → ℕ} {T : List ℕ} (hg : 0 < g) (ok : Fields s g T f)
    (off : ℕ) {k i j : ℕ} (size : k ≤ g) (hi : i < k) (hj : j < s) :
    (extract s g T off k).testBit (i*s+j) = (f (off+i)).testBit j := by
  have h := PackedRam.index_split off g
  have r := Nat.mod_lt off hg
  have bit {u v : ℕ} (h : u < v) : u*s+j < v*s := by
    have a := Nat.mul_le_mul_right s h
    rw [Nat.succ_mul] at a
    omega
  rw [extract,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  simp only [bit hi,decide_true,Bool.true_and]
  rw [Nat.testBit_two_pow_mul_add _ (ok _).1]
  by_cases fit : off%g+i < g
  · rw [show i*s+j+(off%g)*s = (off%g+i)*s+j by ring,ite_eq_left (bit fit),
        (ok _).2 _ fit _ hj,show off/g*g+(off%g+i) = off+i by omega]
  · have lt := Nat.mul_le_mul_right s (not_lt.mp fit)
    rw [add_mul] at lt
    have e : (off%g+i-g)*s = off%g*s+i*s-g*s := by rw [Nat.sub_mul,add_mul]
    rw [ite_eq_right (by omega),show i*s+j+off%g*s-g*s = (off%g+i-g)*s+j by omega,
      (ok _).2 _ (by omega : off%g+i-g < g) _ hj,Nat.succ_mul,
      show off/g*g+g+(off%g+i-g) = off+i by omega]

end
end ThinMatmul.WordRAM
