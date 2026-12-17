import ThinMatmul.PopulationEstimate
import ThinMatmul.MultiSchedule

/-!
Explicit integer parameters for the four-label construction. Use the numerical
constant 8192 in the initial copy and dot exponents. All subsequent
dimensions are computed by the actual mirrored batch schedule.
-/
namespace ThinMatmul.Population
open ThinMatmul.Dyadic ThinMatmul.MultiState

def ell (n : Nat) := (n-1).log2+1
def baseBits (n : Nat) := 8192*n^8*ell n^2
def reservedBits (n : Nat) := 12*ell n*n^8
def reserved (n : Nat) := 2^reservedBits n

def start (n : Nat) : Dots :=
  ⟨2^(baseBits n-reservedBits n),2^baseBits n,2^baseBits n⟩

def finishDots (n : Nat) := dimensions (start n) (n^8) n (20*ell n) (level n)
def copies (n : Nat) := reserved n * (finishDots n).copies
def side (n : Nat) := (finishDots n).side
def width (n : Nat) := min (finishDots n).width (side n)
def terms (n : Nat) := reserved n * products (start n) (n^8) n

variable {n : Nat}

theorem ell_pos (n : Nat) : 0 < ell n := Nat.succ_pos _
theorem ell_lower (n : Nat) : n ≤ 2^ell n := by
  have h := Nat.lt_log2_self (n:=n-1)
  unfold ell
  omega

theorem ell_small (hn : 257 ≤ n) : 20*ell n ≤ n := by
  have h (k : Nat) (hk : 8 ≤ k) : 20*(k+1) ≤ 2^k := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases e : k = 7
      · subst k; decide
      · have := ih (by omega)
        rw [Nat.pow_succ]
        omega
  have e := (Nat.le_log2 (n:=n-1) (by omega)).mpr (show 2^8 ≤ n-1 by omega)
  exact Nat.le_trans (h _ e) (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))

theorem level_ell (n : Nat) : level n ≤ ell n ∧ ell n ≤ 2*level n := by
  unfold level ell
  omega

theorem ell_square (n : Nat) : ell n ^ 2 ≤ 8*r n := by
  have h (m : Nat) : m^2 ≤ 2*2^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      by_cases e : m ≤ 2
      · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl|rfl|rfl <;> decide
      · have hm := Nat.mul_le_mul_right m (show 3 ≤ m by omega)
        rw [show (m+1)^2 = m^2 + 2*m + 1 by grind,Nat.pow_succ 2 m]
        rw [Nat.pow_two] at ih ⊢
        omega
  have q := Nat.pow_le_pow_left (level_ell n).2 2
  rw [Nat.mul_pow] at q
  have e := h (level n)
  unfold r
  omega

theorem mesh_size (hn : 257 ≤ n) :
    0 < r n ∧ r n ≤ n ∧ r n*r n ≤ 4*n := by
  have h := (level_bounds (n:=n) (by omega)).2
  rw [Nat.pow_two] at h
  have h' : 2^level n ≤ n := by
    by_cases e : 2^level n ≤ n
    · exact e
    · have a := Nat.mul_le_mul_right (2^level n) (show 4 ≤ 2^level n by omega)
      omega
  exact ⟨Nat.pow_pos (by decide),h',Nat.le_of_lt h⟩

theorem root_size (hn : 257 ≤ n) :
    n ≤ n^8 ∧ n*(n*r n) ≤ n^8 ∧ n*r n ≤ n^8 := by
  have h := (mesh_size hn).2.1
  have e : n*(n*r n) ≤ n^8 := by
    apply Nat.le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_left n h))
    rw [show n*(n*n) = n^3 by grind]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have l : n ≤ n^8 := by simpa using Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 1 ≤ 8)
  have q := Nat.mul_le_mul_right (n*r n) (show 1 ≤ n by omega)
  exact ⟨l,e,by omega⟩

theorem weight_one (n : Nat) : n^8 ≤ n^8*ell n^2 := by
  simpa using Nat.mul_le_mul_left (n^8) (show 1 ≤ ell n^2 from Nat.pow_pos (ell_pos n))

theorem weight_ell (n : Nat) : n^8*ell n ≤ n^8*ell n^2 := by
  apply Nat.mul_le_mul_left
  simpa using Nat.pow_le_pow_right (ell_pos n) (by decide : 1 ≤ 2)

theorem weight_mesh (n : Nat) : n^8*ell n^2 ≤ 8*(r n*n^8) := by
  have h := Nat.mul_le_mul_left (n^8) (ell_square n)
  rwa [show 8*(r n*n^8) = n^8*(8*r n) by grind]

theorem parameter_limits (hn : 257 ≤ n) : Limits n (20*ell n) (n^8) := by
  have e : n^8 ≤ 2^(8*ell n) := by
    rw [Nat.mul_comm 8,Nat.pow_mul]
    exact Nat.pow_le_pow_left (ell_lower n) _
  have h := Nat.mul_le_mul_left 2 e
  rw [Nat.mul_comm 2 (2^(8*ell n)),← Nat.pow_succ] at h
  exact ⟨by omega,ell_small hn,Nat.le_refl _,
    Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by have := ell_pos n; omega))⟩

theorem reserve_bits (n : Nat) :
    6100*(n^8*ell n^2) ≤ baseBits n - reservedBits n ∧ reservedBits n ≤ baseBits n := by
  have h := weight_ell n
  unfold baseBits reservedBits
  rw [show 12*ell n*n^8 = 12*(n^8*ell n) by grind, Nat.mul_assoc 8192]
  omega

theorem reserved_height (n : Nat) : reserved n = (2^(12*ell n))^(n^8) := by
  rw [reserved,reservedBits,Nat.pow_mul]

theorem restore (n : Nat) : reserved n * (start n).copies = 2^baseBits n := by
  change 2^reservedBits n * 2^(baseBits n-reservedBits n) = _
  rw [← Nat.pow_add,Nat.add_sub_of_le (reserve_bits n).2]

theorem terms_eq (n : Nat) : terms n = 2^(4*baseBits n+2*n^9) := by
  have e : (2^n)^(2*n^8) = 2^(2*n^9) := by
    rw [← Nat.pow_mul,show n*(2*n^8) = 2*n^9 by grind]
  rw [terms,products,e,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,← Nat.mul_assoc,restore]
  change 2^baseBits n * 2^baseBits n * 2^baseBits n * 2^baseBits n * 2^(2*n^9) = _
  simp only [← Nat.pow_add]
  congr 1
  omega

end ThinMatmul.Population
