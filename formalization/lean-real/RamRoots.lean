import RamGenerator
import RamSerialize
/-! Select the root dimensions without logarithms. The loop stops on
the first admissible integer and the fuel is the original dimension.
The proof bounds both the number of iterations and every trial power. -/
namespace ThinMatmul.WordRAM
open PackedRam (RoundedRoot)
open Straight (MM)
variable {n m a b c d e f t h C W g D : ℕ}

structure Trial where
  value : ℕ
  checks : ℕ
  peak : ℕ

def seek (n t : ℕ) : ℕ → ℕ → Trial
  | 0, i => ⟨i,0,0⟩
  | k+1, i =>
    let z := i^t
    if n ≤ z then ⟨i,1,z⟩ else
      let r := seek n t k (i+1)
      ⟨r.value,r.checks+1,max z r.peak⟩

def root (n t : ℕ) := (seek n t n 0).value

theorem seek_exact (ok : RoundedRoot n t a) (fuel i : ℕ) (lo : i ≤ a) (hi : a ≤ i+fuel) :
    let out := seek n t fuel i
    out.value = a ∧ out.checks+i ≤ a+1 ∧ out.peak ≤ a^t := by
  induction fuel generalizing i with
  | zero =>
    simp only [seek]
    omega
  | succ k ih =>
    rw [seek]
    by_cases near : i = a
    · subst i
      simp [ok.1,add_comm]
    have low := (Nat.pow_le_pow_left (by omega : i ≤ a-1) t).trans_lt ok.2
    simp only [ite_eq_right (not_le.mpr low)]
    obtain ⟨u,v,w⟩ := ih (i+1) (by omega) (by omega)
    exact ⟨u,by omega,max_le (Nat.pow_le_pow_left lo _) w⟩

theorem root_at (ht : 0 < t) (ok : RoundedRoot n t a) :
    root n t = a ∧ (seek n t n 0).checks ≤ a+1 ∧ (seek n t n 0).peak ≤ 2^t*n := by
  have ub : a ≤ n := by
    by_contra! fail
    have := (Nat.le_self_pow ht.ne' (a-1)).trans_lt ok.2
    omega
  obtain ⟨e,f,g⟩ := seek_exact ok n 0 (Nat.zero_le _) (by omega)
  exact ⟨e,by omega,g.trans (PackedRam.root_bound ok)⟩

theorem root_ok (hn : 0 < n) (ht : 0 < t) : RoundedRoot n t (root n t) := by
  have large : ∃ j : ℕ, n ≤ j^t := ⟨n,Nat.le_self_pow ht.ne' _⟩
  have le := Nat.find_spec large
  have pos : 0 < Nat.find large := by
    by_contra! fail
    rw [Nat.eq_zero_of_le_zero fail,zero_pow ht.ne'] at le
    omega
  have ok : RoundedRoot n t (Nat.find large) :=
    ⟨le,lt_of_not_ge (Nat.find_min large (m:=Nat.find large-1) (by omega))⟩
  rw [(root_at ht ok).1]
  exact ok

/-- The sole external routine for the signed addition and product
array on the small shape. A sound and complete search can use any
certificate-producing strategy. -/
abbrev Designer := ℕ → ℕ → ℕ → ℕ → Option Program

def Complete (s : Designer) : Prop :=
  ∀ {a b c n} {P : MM a b c}, P.work ≤ n → P.Correct →
    ∃ Q : MM a b c, s a b c n = some (machine Q) ∧ Q.Correct ∧ Q.work ≤ n

theorem complete : Complete generate := by
  intro a b c n P le ok
  obtain ⟨_,Q,hit,rfl,v,_,w⟩ := generate_ok le ok
  rw [machine,work_lower] at w
  exact ⟨Q,hit,v,w⟩

def template (s : Designer) (a b c D : ℕ) := s a b c (D*(a*c))

def selection (s : Designer) (d e f t D : ℕ) :=
  template s (root d t) (root e t) (root f t) D

def rootTime (d e f t : ℕ) :=
  (32+t)*((seek d t d 0).checks + (seek e t e 0).checks + (seek f t f 0).checks + 3)

theorem root_time (ht : 0 < t) (a₀ : 0 < a) (c₀ : 0 < c)
    (x : RoundedRoot d t a) (y : RoundedRoot e t b) (z : RoundedRoot f t c)
    (le : b ≤ a) : rootTime d e f t ≤ (32+t)*9*(a*c)^t := by
  have u := (root_at ht x).2.1
  have v := (root_at ht y).2.1
  have w := (root_at ht z).2.1
  have one := Nat.mul_pos a₀ c₀
  have i := Nat.le_mul_of_pos_right a c₀
  have j := Nat.le_mul_of_pos_left c a₀
  have k := Nat.le_self_pow ht.ne' (a*c)
  rw [rootTime,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem root_le (le : e ≤ d) (x : RoundedRoot d t a)
    (y : RoundedRoot e t b) : b ≤ a := by
  by_contra! gt
  exact (not_lt_of_ge (le.trans (x.1.trans (Nat.pow_le_pow_left
    (by omega : a ≤ b-1) t)))) y.2

variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def makeChip (valid : Valid l) (W h C : ℕ) : Option (Image (2*C)) :=
  if hh : 0 < h then
    if hc : 0 < C then
      if cap : capacity h C ≤ W then
        if fit : lengthBits 1 (layout l (PackedRam.lanes h (lengthBits 0 l))) ≤ 2*C*h then
          some (image (room_of_capacity (W:=W) hh (by omega : 0 < 2*C)
            (by rw [← mul_assoc];exact cap)) fit (layout_valid _ _ valid))
        else none
      else none
    else none
  else none

theorem makeChip_ok (valid : Valid l) (hh : 0 < h) (hs : 0 < lengthBits 0 l)
    (small : lengthBits 0 l ≤ C*h) (cap : capacity h C ≤ W) :
    ∃ p, makeChip valid W h C = some p ∧ p.chip.Small h ∧
      p.chip.Correct W h (layout l (PackedRam.lanes h (lengthBits 0 l))) := by
  have hc := Nat.pos_of_mul_pos_right (hs.trans_le small)
  have fit : lengthBits 1 (layout l (PackedRam.lanes h (lengthBits 0 l))) ≤ 2*C*h := by
    refine (len_bound _).2.trans ?_
    rw [bits_layout,mul_assoc 2 C]
    exact Nat.mul_le_mul_left _ (PackedRam.lane_bits hs small).2
  rw [makeChip,dite_eq_left hh,dite_eq_left hc,dite_eq_left cap,dite_eq_left fit]
  exact ⟨_,rfl,image_ok ..⟩

end ThinMatmul.WordRAM
