import HistoryScheduleRoom
import WindowTestBit
/-! The insertion mask can be computed by integer comparisons alone.
No representative of a localized ring element is needed. -/
set_option maxHeartbeats 900000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
open IntegralAlgebra
open PackedHistory (History Batch Rank push empty xTerm yTerm zTerm residue)
open PackedRestriction (Tag Slot Dot Wire Dimensions mark perLeg)
open Recover (detect signal signal_ok)
variable {l : List Batch} {a : Fin 3} {b : Batch} {R : Dimensions} {d B m : ℕ}
  {hm : 0 < m}

def pulse (B : ℕ) (tail : List Batch) (a : Fin 3) (p : PackedHistory.Columns) (r : Rank b)
    (u : Slot) (t : PackedDigit.Triple) : Bool :=
  if a = b.held then decide (residue B b (xTerm B tail b (fun _ => u.1)) = t.1)
  else if a = b.left then decide (residue B b (yTerm B tail p r (fun _ => u.2.1)) = t.2.1)
  else decide (residue B b (zTerm B tail r (fun _ => u.2.2)) = t.2.2)

def combine (B : ℕ) (a : Fin 3) (u : Slot) :
    {l : List Batch} → PackedHistory.Columns → History l → Tag l → Bool
  | [],_,_,_ => true
  | _::l,p,(r,x),(t,q) =>
    pulse B l a p r u t && combine B a u (push B p r) x q

section
variable {E : Type} [Lean.Grind.CommRing E]
theorem pulse_eq (B : ℕ) (tail : List Batch) (a : Fin 3) (p : PackedHistory.Columns) (r : Rank b)
    (u : Slot) (t : PackedDigit.Triple) :
    (perLeg B tail a p r u t : E) = if pulse B tail a p r u t then 1 else 0 := by
  unfold pulse perLeg
  split
  · simp [MultiTensor.delta]
  · split <;> simp [MultiTensor.delta]

theorem combine_eq (B : ℕ) (a : Fin 3) (u : Slot) (p : PackedHistory.Columns) (x : History l) (t : Tag l) :
    (mark B a u p x t : E) = if combine B a u p x t then 1 else 0 := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨r,x⟩ := x
    obtain ⟨t,y⟩ := t
    rw [mark,combine,pulse_eq,ih]
    cases pulse B l a p r u t <;>
      simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,ite_false,ite_true,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.one_mul]

end
def accepts [DecidableEq (Wire R d)] (B : ℕ) (a : Fin 3)
    (point : Slot → Wire R d) (x : History l) (q : Dot) (j : Tag l) (z : Wire R d) :=
  let u := PackedRestriction.place B x a q
  decide (point u = z) && combine B a u empty x j

theorem accepts_eq [DecidableEq (Wire R d)] (hm : 0 < m) (B : ℕ) (a : Fin 3)
    (point : Slot → Wire R d) (x : History l) (q : Dot) (j : Tag l) (z : Wire R d) :
    accepts B a point x q j z = detect hm B a point x q j z := by
  unfold accepts detect
  dsimp only
  by_cases hz : point (PackedRestriction.place B x a q) = z
  · rw [ite_eq_left hz,decide_eq_true hz,Bool.true_and]
    have hh := @combine_eq l (K hm) (wired hm) B a (PackedRestriction.place B x a q) empty x j
    refine Eq.trans ?_ (congrArg signal hh.symm)
    have yes : signal (1 : K hm) = true := by
      simp only [signal]
      rw [← (extension hm).h.one,Recover.integral_embed,← (tower m).D.embed_one,(tower m).D.retract]
      rfl
    have no : signal (0 : K hm) = false :=
      Bool.eq_false_iff.mpr (fun e => (signal_ok (x:=(0:K hm)) (.inl rfl)).mp e rfl)
    cases combine B a (PackedRestriction.place B x a q) empty x j
    · exact no.symm
    · exact yes.symm
  · simp [hz]

end ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
