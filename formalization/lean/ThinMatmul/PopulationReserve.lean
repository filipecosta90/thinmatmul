import ThinMatmul.PopulationDimension

/-!
Logarithmic reserves suffice to run the integral copy and dot
updates. The same per-batch upper bound covers copy expenditure
and any negative part of a dot gain.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n k d I V : Nat} {J : Job} {R : K}

def cost (L : Log K) (n k d : Nat) (R t : K) :=
  slotSlack L n d + digitRate R d n k * Gains.step L t

def reserve (L : Log K) (n d : Nat) (R : K) :=
  (165*(n:K)+6*d)*L.ln 2 + (d:K)*R

structure Good (L : Log K) (d : Nat) (R : K) (J : Job) : Prop where
  valid : J.move.Valid
  size : J.size ≤ d
  bounded : L.ln (mult J.move J.early:K) ≤ R

theorem log_reflect (L : Log K) {x y : K} (hx : 0 < x) (hy : 0 < y)
    (h : L.ln x ≤ L.ln y) : x ≤ y := by
  have lo := (log_sandwich L hx hy).1
  rw [L.quotient _ _ hx hy] at lo
  have := mul_le_mul_of_nonneg_left (show L.ln x-L.ln y ≤ 0 by grind) (show 0 ≤ x by grind)
  grind

theorem copy_bound (L : Log K) (h : Limits n k d) (hs : J.size ≤ d) :
    L.ln (J.copyNeed n k:K) ≤ (165*(n:K)+6*d)*L.ln 2 := by
  have test := (test_log L h.pos h.short (Nat.le_trans hs h.roots)).2
  obtain ⟨ha,hb,hc⟩ := order_range h.short J.reads
  have hl := log_mono L (cast_pos (Nat.lt_of_lt_of_le ha hb)) (cast_le hc)
  rw [log_binary] at hl
  have hn := h.pos
  have hk := h.short
  have hm : J.digits n*(n+k+1) ≤ 6*d := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ (show n+k+1 ≤ 3*n by omega))
    rw [show J.digits n*(3*n) = 3*(n*J.digits n) by grind]
    have := (J.digits_bound hn hs).1
    omega
  have q := cast_le (K:=K) hm
  rw [Semiring.natCast_mul,Semiring.natCast_mul,show ((6:Nat):K) = 6 by grind] at q
  have h₂ := (log_two L).1
  have r := mul_le_mul_of_nonneg_right q (show 0 ≤ L.ln 2 by grind)
  rw [Semiring.mul_assoc] at r
  have y := mul_le_mul_of_nonneg_left hl (show (0:K) ≤ J.digits n from natCast_nonneg)
  rw [copy_need_log L J h.short,Semiring.right_distrib]
  exact OrderedAdd.add_le_add test (Std.le_trans y r)

theorem Good.dot_bound {L : Log K} (ok : Good L d R J) :
    L.ln (J.dotNeed:K) ≤ (d:K)*R := by
  have hp : 0 < mult J.move J.early := by have := (mult_range ok.valid J.early).1; omega
  rw [dot_need_eq ok.valid,log_nat_pow L hp]
  exact product_le (cast_le ok.size) ok.bounded (log_nat_nonneg L hp) natCast_nonneg

theorem Good.nonneg {L : Log K} (ok : Good L d R J) : 0 ≤ R := by
  have hp : 0 < mult J.move J.early := by have := (mult_range ok.valid J.early).1; omega
  exact Std.le_trans (log_nat_nonneg L hp) ok.bounded

theorem Good.fits {L : Log K} (ok : Good L d R J) (h : Limits n k d)
    (pi : 0 < I) (pv : 0 < V)
    (ci : reserve L n d R ≤ L.ln (I:K)) (dv : reserve L n d R ≤ L.ln (V:K)) :
    J.copyNeed n k ≤ I ∧ J.dotNeed ≤ V := by
  have hn : (0:K) ≤ n := natCast_nonneg
  have hd : (0:K) ≤ d := natCast_nonneg
  have hl := (log_two L).1
  have c := mul_nonneg (show 0 ≤ 165*(n:K)+6*d by grind) (show 0 ≤ L.ln 2 by grind)
  have e := mul_nonneg hd ok.nonneg
  have i := copy_bound L h ok.size
  have v := ok.dot_bound
  have m := (mult_range ok.valid J.early).1
  have p : 0 < J.dotNeed := by rw [dot_need_eq ok.valid]; exact Nat.pow_pos (by omega)
  unfold reserve at *
  exact ⟨cast_le_iff.mp (log_reflect L (cast_pos (copy_positive J h.short)) (cast_pos pi) (by grind)),
    cast_le_iff.mp (log_reflect L (cast_pos p) (cast_pos pv) (by grind))⟩

theorem Good.cost_cap {L : Log K} (ok : Good L d R J) (h : Limits n k d) :
    dotError L n J.size (J.digits n) k ≤ cost L n k d R (frac K J.move) ∧
    copySlack L n + extra L J n k ≤ cost L n k d R (frac K J.move) := by
  have digit := dot_overhead L h.pos k ok.valid (Job.word_spec ok.valid) ok.size ok.bounded
  have q := slot_nonneg L n d
  have x := omitted_mono L n ok.size
  have z := slot_nonneg L n J.size
  have l := (log_two L).1
  have r : 0 ≤ (J.digits n:K)*((k:K)*L.ln 2) := mul_nonneg natCast_nonneg
    (mul_nonneg natCast_nonneg (by grind))
  unfold overhead dotError at digit
  change L.ln 2+omitted L n J.size + (J.digits n:K)*((k:K)*L.ln 2) ≤ _ at digit
  unfold dotError cost slotSlack extra
  split <;> grind

theorem Good.cost_nonneg {L : Log K} (ok : Good L d R J) (h : Limits n k d) :
    0 ≤ cost L n k d R (frac K J.move) := by
  have e := (ok.cost_cap h).1
  have q := (slot_nonneg L n J.size).2.1
  have l := (log_two L).1
  have r : 0 ≤ (J.digits n:K)*((k:K)*L.ln 2) := mul_nonneg natCast_nonneg
    (mul_nonneg natCast_nonneg (by grind))
  unfold dotError at e
  grind

theorem Good.update {L : Log K} (ok : Good L d R J) (h : Limits n k d)
    (ci : J.copyNeed n k ≤ I) (dv : J.dotNeed ≤ V) :
    0 < J.copies n k I ∧ 0 < J.dots n k V ∧ J.copies n k I ≤ I ∧
    L.ln (I:K) ≤ L.ln (J.copies n k I:K) + cost L n k d R (frac K J.move) ∧
    L.ln (V:K) + earned L J.move J.early J.size ≤
      L.ln (J.dots n k V:K) + cost L n k d R (frac K J.move) := by
  have hj := Nat.le_trans (J.digits_bound h.pos ok.size).2 h.digits
  obtain ⟨pi,lo,hi⟩ := copy_loss L h.pos h.short (Nat.le_trans ok.size h.roots) hj ci
  rw [dot_need_eq ok.valid] at dv
  obtain ⟨pv,vg⟩ := dot_gain L h.pos h.short ok.valid (Job.word_spec ok.valid) dv J.reads
  change L.ln (V:K) + earned L J.move J.early J.size ≤
    L.ln (J.dots n k V:K) + dotError L n J.size (J.digits n) k at vg
  obtain ⟨ec,ed⟩ := ok.cost_cap h
  have l := (log_two L).1
  have e : 0 ≤ extra L J n k := by
    unfold extra
    split
    · exact mul_nonneg natCast_nonneg (mul_nonneg natCast_nonneg (by grind))
    · grind
  have ip := Nat.lt_of_lt_of_le (copy_positive J h.short) ci
  exact ⟨pi,pv,cast_le_iff.mp (log_reflect L (cast_pos pi) (cast_pos ip) (by grind)),
    by grind,by grind⟩

end ThinMatmul.Population
