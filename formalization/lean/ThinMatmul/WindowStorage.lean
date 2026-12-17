import ThinMatmul.WindowTests
import ThinMatmul.GradedMomentsCutoff

/-!
# Storage at the signed tests

Each active grade contributes both lists at every time in the closed
interval. A shared endpoint is paid once per band. Repeated bands,
letters and words need no deduplication for the estimate.
-/

namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.WeightedScan ThinMatmul.GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {S : Type} {A : Type v} {K : Type u} {P : Nat}

namespace Band
variable (b : Band S A)

/-- Both endpoints are included. Reversed intervals are empty. -/
def duration := b.hi+1-b.lo

def times := List.range' b.lo b.duration

theorem times_length : b.times.length = b.duration := List.length_range'

theorem in_times (j : Nat) : j ∈ b.times ↔ b.lo ≤ j ∧ j ≤ b.hi := by
  rw [times,List.mem_range']
  unfold duration
  constructor
  · rintro ⟨i,hi,eq⟩
    omega
  · intro h
    exact ⟨j-b.lo,by omega,by omega⟩

variable [Field A] [LE A] [DecidableLE A] (all : Schedule S) (t : Nat) (γ : A) (n : Nat)

def saved : List (Nat × List S) :=
  b.times.flatMap fun j => (Cutoff.stored (b.z n) γ all.entries t).map (Prod.mk j)

theorem saved_size :
    (b.saved all t γ n).length =
      b.duration * (Cutoff.stored (b.z n) γ all.entries t).length := by
  simp [saved,List.length_flatMap,List.map_const',List.sum_replicate_nat,times_length]

theorem saved_iff (j : Nat) (w : List S) :
    (j,w) ∈ b.saved all t γ n ↔
      b.lo ≤ j ∧ j ≤ b.hi ∧ w ∈ Cutoff.stored (b.z n) γ all.entries t := by
  simp [saved,in_times,and_assoc]
  grind

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

theorem marked_iff (j : Nat) (s : Tuple S t) :
    (j,entries t s) ∈ b.saved all t γ n ↔ b.marked n γ j t s := by
  rw [saved_iff,Cutoff.stored_iff]
  simp only [marked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    covered all t s,true_and,Cutoff.high,and_assoc]

end Band

def visits (bs : List (Band S A)) := (bs.map Band.duration).sum

variable [Field A] [LE A] [DecidableLE A] (bs : List (Band S A))
    (all : Schedule S) (t : Nat) (γ : A) (n : Nat)

def cacheList := bs.flatMap fun b => b.saved all t γ n

theorem cache_size :
    (cacheList bs all t γ n).length =
      (bs.map fun b => b.duration * (Cutoff.stored (b.z n) γ all.entries t).length).sum := by
  simp only [cacheList,List.length_flatMap,Band.saved_size]

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

section Correct
variable [CommRing K] (l : List (Step K S P)) (bs : List (Band S A))
    (all : Schedule S) (t : Nat) (γ : A) (n : Nat)

theorem cache_iff (j : Nat) (s : Tuple S t) :
    (j,entries t s) ∈ cacheList bs all t γ n ↔ (checked l bs t γ n).stored j s := by
  change _ ↔ bs.any (fun b => b.marked n γ j t s) = true
  simp only [cacheList,List.mem_flatMap,List.any_eq_true,Band.marked_iff]

theorem cache_term (j : Nat) (s : Tuple S t) (z : GradedExpansion.Term K (Tuple S t))
    (hz : z ∈ (checked l bs t γ n).expand j s) :
    z.depth = 0 ∨ (z.depth,entries t z.slot) ∈ cacheList bs all t γ n := by
  rw [cache_iff l]
  exact (checked l bs t γ n).stops j s z hz

end Correct

variable (E : Exponential A)

/-- The unscaled signed moment hypothesis is per band, independent
of the number of times the test runs. -/
def Moments : Prop :=
  ∀ b ∈ bs, ∀ sign, mass (Cutoff.signed (b.z n) sign) E all.entries ≤
    (all.size:A) * E.e γ

theorem cache_count (moment : Moments bs all γ n E) :
    ((cacheList bs all t γ n).length:A) * E.e ((t:A)*γ) ≤
      (visits bs:A) * (2*((all.size:A)*E.e (-γ))^t) := by
  induction bs with
  | nil => simp [cacheList,visits,Semiring.natCast_zero,Semiring.zero_mul,Std.le_refl]
  | cons b bs ih =>
    have head := Cutoff.stored_count (b.z n) γ E all.entries t (moment b List.mem_cons_self)
    have front := OrderedRing.mul_le_mul_of_nonneg_left head
      (OrderedRing.natCast_nonneg (R:=A) (a:=b.duration))
    have tail := ih fun a ha => moment a (List.mem_cons_of_mem _ ha)
    rw [visits,List.map_cons,List.sum_cons,Semiring.natCast_add,Semiring.right_distrib]
    change ((b.saved all t γ n ++ cacheList bs all t γ n).length:A) * _ ≤ _
    rw [List.length_append,Band.saved_size,Semiring.natCast_add,Semiring.right_distrib,
      Semiring.natCast_mul,Semiring.mul_assoc]
    exact OrderedAdd.add_le_add front tail

theorem cache_bound_moment (moment : Moments bs all γ n E) :
    ((cacheList bs all t γ n).length:A) ≤
      (visits bs:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right
    (cache_count bs all t γ n E moment) (E.nonneg (-((t:A)*γ)))
  rw [Semiring.mul_assoc,← E.add,show (t:A)*γ + -((t:A)*γ) = 0 by grind,
    E.zero,Semiring.mul_one,CommSemiring.mul_pow,← exp_power] at h
  rw [show -(2*(t:A)*γ) = (t:A)*(-γ) + -((t:A)*γ) by grind,E.add]
  simpa only [Semiring.mul_assoc] using h

theorem cache_bound (localExp : LocalBounds E) (pos : 0 ≤ γ)
    (laws : ∀ b ∈ bs, Distributed (b.z n) γ all.entries) :
    ((cacheList bs all t γ n).length:A) ≤
      (visits bs:A)*2*(all.size:A)^t*E.e (-(2*(t:A)*γ)) :=
  cache_bound_moment bs all t γ n E (fun b hb => signed_moment E localExp pos (laws b hb))

end ThinMatmul.WindowPower
