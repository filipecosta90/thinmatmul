import ThinMatmul.PopulationCopies

/-!
Per-batch loss in the first input dimension. When X reads, ordinary
outputs shrink from L to L−h. Exchange outputs keep length L on
the first move and shrink on the second. When X is held, only
the copy count matters. The excess digit length cancels between
the copy and dot counts.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {n k d I V : Nat} {J : Job}

structure Limits (n k d : Nat) : Prop where
  pos : 0 < n
  short : k ≤ n
  roots : d ≤ n^8
  digits : 2*d ≤ 2^k

def Job.long (J : Job) :=
  if J.early then (counts J.move J.early J.size).exchange else 0

def Job.parentX (J : Job) := J.move.before^J.size
def Job.childX (J : Job) := J.move.before^J.long * J.move.after^(J.size-J.long)

def Job.loss (J : Job) (L : Log K) (n k I V : Nat) :=
  L.ln (I:K)-L.ln (J.copies n k I:K) +
    if J.reads then L.ln (V:K)-L.ln (J.dots n k V:K)+earned L J.move J.early J.size else 0

def slotSlack (L : Log K) (n d : Nat) := copySlack L n + L.ln 2 + omitted L n d

theorem root_log (L : Log K) (ok : J.move.Valid) :
    L.ln (J.parentX:K) - L.ln (J.childX:K) = earned L J.move J.early J.size := by
  have hu := ok.1
  have hb : 0 < J.move.before := Nat.mul_pos (by omega) ok.2
  have ha : 0 < J.move.after := Nat.mul_pos (by omega) ok.2
  have hc := count_fits ok J.early J.size
  unfold Counts.Fits at hc
  have hl : J.long ≤ J.size := by unfold Job.long; split <;> omega
  rw [Job.parentX,Job.childX,Semiring.natCast_mul,
    log_mul L (cast_pos (Nat.pow_pos hb)) (cast_pos (Nat.pow_pos ha)),
    log_nat_pow L hb,log_nat_pow L hb,log_nat_pow L ha,
    cast_sub hl,earned,step_log L ok]
  unfold Job.long
  split <;> grind

theorem dot_need_eq (ok : J.move.Valid) : J.dotNeed = (mult J.move J.early)^J.size := by
  rw [Job.dotNeed,(Job.p_spec ok).2]

theorem job_dots_pos (J : Job) (ok : J.move.Valid) (fit : J.dotNeed ≤ V) (n k : Nat) :
    0 < J.dots n k V := by
  have hm := (mult_range ok J.early).1
  have hv : 0 < V/J.dotNeed := (Nat.le_div_iff_mul_le (by
    rw [dot_need_eq ok]; exact Nat.pow_pos (by omega))).mpr (by simpa using fit)
  exact Nat.mul_pos (Nat.mul_pos hv (Nat.pow_pos (Nat.pow_pos (by decide))))
    (Nat.pow_pos (Job.p_spec ok).1)

theorem slot_nonneg (L : Log K) (n d : Nat) :
    0 ≤ copySlack L n ∧ 0 ≤ omitted L n d ∧ 0 ≤ slotSlack L n d := by
  have h := (log_two L).1
  have q := mul_nonneg (show (0:K) ≤ n from natCast_nonneg) (show 0 ≤ L.ln 2 by grind)
  have r := log_nat_nonneg L (Nat.succ_pos d)
  rw [Semiring.natCast_succ] at r
  unfold slotSlack copySlack omitted
  rw [Semiring.mul_assoc 165]
  grind

theorem job_dimension (L : Log K) (h : Limits n k d) (ok : J.move.Valid) (hs : J.size ≤ d)
    (ci : J.copyNeed n k ≤ I) (dv : J.dotNeed ≤ V) :
    0 ≤ J.loss L n k I V ∧ J.loss L n k I V ≤ slotSlack L n d := by
  have hj := Nat.le_trans (J.digits_bound h.pos hs).2 h.digits
  obtain ⟨_,lo,hi⟩ := copy_loss L h.pos h.short (Nat.le_trans hs h.roots) hj ci
  have om := omitted_mono L n hs
  have logs := slot_nonneg L n d
  have log2 := (log_two L).1
  rw [Job.loss,slotSlack]
  cases r : J.reads with
  | false =>
    simp only [extra,r,Bool.false_eq_true,ite_false] at *
    grind
  | true =>
    rw [dot_need_eq ok] at dv
    obtain ⟨_,a,b⟩ := returned_log L ok (Job.word_spec ok) dv n k J.reads
    change _ ≤ L.ln (J.dots n k V:K) at a
    change L.ln (J.dots n k V:K) ≤ _ at b
    have e : L.ln (outputLength n k J.reads:K) = (n:K)*L.ln 2+(k:K)*L.ln 2 := by
      rw [r,outputLength,ite_eq_left rfl,log_binary,Semiring.natCast_add,Semiring.right_distrib]
    rw [e,Semiring.left_distrib] at a b
    have g := information_loss L h.pos ok (Job.word_spec ok)
    rw [info_identity L ok] at g
    simp only [extra,r,ite_true,Job.digits] at *
    grind

/-- For readers, loss is the actual logarithm of the dimension ratio
on X, from the copy, dot and changed root factors together. -/
theorem reader_dimension (L : Log K) (h : Limits n k d) (ok : J.move.Valid)
    (r : J.reads = true) (hs : J.size ≤ d) (ci : J.copyNeed n k ≤ I) (dv : J.dotNeed ≤ V) :
    let before := I*V*J.parentX
    let after := J.copies n k I*J.dots n k V*J.childX
    0 < after ∧ 0 ≤ L.ln (before:K) - L.ln (after:K) ∧
    L.ln (before:K) - L.ln (after:K) ≤ slotSlack L n d := by
  have hu := ok.1
  have hm := (mult_range ok J.early).1
  have hb : 0 < J.move.before := Nat.mul_pos (by omega) ok.2
  have ha : 0 < J.move.after := Nat.mul_pos (by omega) ok.2
  have parent : 0 < J.parentX := Nat.pow_pos hb
  have child : 0 < J.childX := Nat.mul_pos (Nat.pow_pos hb) (Nat.pow_pos ha)
  have pi := Nat.lt_of_lt_of_le (copy_positive J h.short) ci
  have pv : 0 < V := Nat.lt_of_lt_of_le (by
    rw [dot_need_eq ok]; exact Nat.pow_pos (by omega)) dv
  have hj := Nat.le_trans (J.digits_bound h.pos hs).2 h.digits
  have qi := (copy_loss L h.pos h.short (Nat.le_trans hs h.roots) hj ci).1
  have qv := job_dots_pos J ok dv n k
  have e := job_dimension L h ok hs ci dv
  rw [Job.loss,ite_eq_left r,← root_log L ok] at e
  refine ⟨Nat.mul_pos (Nat.mul_pos qi qv) child,?_⟩
  rw [Semiring.natCast_mul,log_mul L (cast_pos (Nat.mul_pos pi pv)) (cast_pos parent),
    Semiring.natCast_mul,log_mul L (cast_pos pi) (cast_pos pv),
    Semiring.natCast_mul,log_mul L (cast_pos (Nat.mul_pos qi qv)) (cast_pos child),
    Semiring.natCast_mul,log_mul L (cast_pos qi) (cast_pos qv)]
  grind

end ThinMatmul.Population
