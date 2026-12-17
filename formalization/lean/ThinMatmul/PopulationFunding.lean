import ThinMatmul.PopulationParameters

/-!
Funding all prefix reservations for the explicit parameters of D.
At most 6100 d ℓ² bits per initial coordinate suffice for the
integer schedule. The separate first-dimension loss bound is
2000 n² r bits.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n : Nat}

def budget (L : Log K) (n : Nat) := ((n^8*ell n^2:Nat):K)*L.ln 2

theorem ceil_log (L : Log K) (n : Nat) :
    ceiling L n ≤ 3*(ell n:K)*L.ln 2 ∧ ceiling L n ≤ 3*(ell n:K) := by
  have h : 4*r n ≤ 2^(3*ell n) := by
    rw [r,show (4:Nat) = 2^2 from rfl,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := ell_pos n; have := (level_ell n).1; omega)
  have hp : 0 < 4*r n := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have e := log_mono L (cast_pos hp) (cast_le h)
  rw [log_binary,Semiring.natCast_mul 3,show ((3:Nat):K) = 3 by grind] at e
  have he : (0:K) ≤ ell n := natCast_nonneg
  have hi := mul_le_mul_of_nonneg_left (log_two L).2 (show 0 ≤ 3*(ell n:K) by grind)
  exact ⟨e,Std.le_trans e (by grind)⟩

theorem root_log_upper (L : Log K) (n : Nat) :
    L.ln (((n^8:Nat):K)+1) ≤ (8*(ell n:K)+1)*L.ln 2 := by
  have e := Nat.pow_le_pow_left (ell_lower n) 8
  rw [← Nat.pow_mul,Nat.mul_comm] at e
  have h : n^8+1 ≤ 2^(8*ell n+1) := by
    have : 0 < 2^(8*ell n) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ 2 (8*ell n)]
    omega
  have hlo := log_mono L (cast_pos (Nat.succ_pos _)) (cast_le h)
  rw [Semiring.natCast_succ,log_binary,Semiring.natCast_succ,Semiring.natCast_mul,
    show ((8:Nat):K) = 8 by grind] at hlo
  exact hlo

theorem unit_bits (L : Log K) {a b : Nat} (h : a ≤ b) :
    (a:K)*L.ln 2 ≤ (b:K)*L.ln 2 :=
  mul_le_mul_of_nonneg_right (cast_le h) (by have := (log_two L).1; grind)

theorem slot_bound (L : Log K) (hn : 257 ≤ n) :
    slotSlack L n (n^8) ≤ 250*(n:K)*L.ln 2 := by
  have hl := (log_two L).1
  have he := unit_bits L (show ell n ≤ n by have := ell_small hn; omega)
  have ha := unit_bits L (show 1 ≤ n by omega)
  rw [Semiring.natCast_one,Semiring.one_mul] at ha
  have hr := root_log_upper L n
  rw [Semiring.right_distrib,Semiring.mul_assoc,Semiring.one_mul] at hr
  unfold slotSlack copySlack omitted
  rw [Semiring.mul_assoc 165,Semiring.mul_assoc 250]
  grind

theorem ceiling_cost (L : Log K) (n : Nat) :
    ((20*ell n:Nat):K)*((15+3*ceiling L n)*((n^8:Nat):K))*L.ln 2 ≤ 480*budget L n := by
  have he := cast_le (K:=K) (show 1 ≤ ell n from ell_pos n)
  rw [Semiring.natCast_one] at he
  have ht := (ceil_log L n).2
  have hq : 15+3*ceiling L n ≤ 24*(ell n:K) := by grind
  have hd : (0:K) ≤ ((n^8:Nat):K) := natCast_nonneg
  have hb : 0 ≤ L.ln 2 := by have := (log_two L).1; grind
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hd)
      (show (0:K) ≤ ((20*ell n:Nat):K) from natCast_nonneg)) hb
  apply Std.le_trans h
  rw [budget,Semiring.natCast_mul,Semiring.natCast_mul,Semiring.natCast_pow _ 2,
    show ((20:Nat):K) = 20 by grind]
  exact Std.le_of_eq (by grind)

theorem aggregate_slot (L : Log K) (hn : 257 ≤ n) :
    ((n*r n:Nat):K)*slotSlack L n (n^8) ≤ 250*(((n*(n*r n):Nat):K)*L.ln 2) := by
  have h := mul_le_mul_of_nonneg_left (slot_bound L hn)
    (show (0:K) ≤ ((n*r n:Nat):K) from natCast_nonneg)
  apply Std.le_trans h
  rw [Semiring.natCast_mul n (n*r n)]
  exact Std.le_of_eq (by grind)

theorem dimension_bits (L : Log K) (hn : 257 ≤ n) :
    dimBound L n (n^8) ≤ ((2000*n^2*r n:Nat):K)*L.ln 2 := by
  have h := aggregate_slot L hn
  rw [dimBound,Semiring.mul_assoc,
    show 2000*n^2*r n = 2000*(n*(n*r n)) by grind, Semiring.natCast_mul 2000,
    show ((2000:Nat):K) = 2000 by grind,Semiring.mul_assoc 2000]
  grind

theorem aggregate_cost (L : Log K) (hn : 257 ≤ n) :
    costBound L n (20*ell n) (n^8) ≤ 5840*budget L n := by
  have h := aggregate_slot L hn
  have a := unit_bits L (Nat.le_trans (root_size hn).2.1 (weight_one n))
  have e := ceiling_cost L n
  unfold costBound
  change _ ≤ budget L n at a
  grind

theorem reserve_bound (L : Log K) (hn : 257 ≤ n) :
    reserve L n (n^8) (ceiling L n) ≤ 174*budget L n := by
  have h := unit_bits L (Nat.le_trans (root_size hn).1 (weight_one n))
  have e := unit_bits L (weight_one n)
  have q := unit_bits L (weight_ell n)
  have hm := mul_le_mul_of_nonneg_left (ceil_log L n).1
    (show (0:K) ≤ ((n^8:Nat):K) from natCast_nonneg)
  rw [show ((n^8:Nat):K)*(3*(ell n:K)*L.ln 2) =
    3*(((n^8*ell n:Nat):K)*L.ln 2) by rw [Semiring.natCast_mul]; grind] at hm
  unfold reserve budget
  rw [Semiring.right_distrib,Semiring.mul_assoc 165,Semiring.mul_assoc 6]
  grind

theorem funded_start (L : Log K) (hn : 257 ≤ n) :
    Funded L (start n) (needed L n (20*ell n) (n^8)) := by
  have c := aggregate_cost L hn
  have b := reserve_bound L hn
  have pos := (log_two L).1
  have z : 0 ≤ budget L n := mul_nonneg natCast_nonneg (by grind)
  have k := unit_bits L (reserve_bits n).1
  rw [Semiring.natCast_mul 6100,show ((6100:Nat):K) = 6100 by grind,
    Semiring.mul_assoc 6100] at k
  change 6100 * budget L n ≤ _ at k
  have s := unit_bits L (Nat.sub_le (baseBits n) (reservedBits n))
  unfold needed start
  refine ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),Nat.pow_pos (by decide),?_,?_,?_⟩ <;>
    simp only [log_binary] <;> grind

end ThinMatmul.Population
