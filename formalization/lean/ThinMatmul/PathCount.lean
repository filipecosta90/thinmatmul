import ThinMatmul.WindowPath

/-! A polynomial predecessor bound and a total band charge O(n/ell n)
give an exponential-in-q bound for the entire short path expansion.
This also allows the doubled root count used in the dyadic readers. -/
namespace ThinMatmul.PathCount
open Population (ell ell_pos ell_lower)
open ScanCost WideList BlockVariance
variable {n φ q t d a steps P C D cost : Nat}

def factor (C D : Nat) := (C+3)*28*(D+1)

theorem base (hn : 2 ≤ n) (poly : steps*P ≤ n^C) :
    2*(steps*P)+1 ≤ 2^(ell n * (C+2)) := by
  have h : 0 < n^C := Nat.pow_pos (by omega)
  rw [Nat.pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left (ell_lower n) _)
  rw [Nat.pow_add]
  have four : 4 ≤ n^2 := Nat.pow_le_pow_left hn 2
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ four)
  omega

theorem charge (p : Parameters n φ q t d) (roots : a ≤ 2*d)
    (weight : cost*ell n ≤ D*n) :
    (t+cutoff (6*t*a*cost) n)*ell n ≤ 28*(D+1)*q := by
  have hn := p.positive.1
  have he : ell n ≤ n := by
    have := Nat.log2_le_self (n-1)
    unfold ell
    omega
  have h : (cost+1)*ell n ≤ (D+1)*n := by rw [Nat.succ_mul,Nat.succ_mul]; omega
  have raw : 6*t*a*cost ≤ 6*t*(2*d)*(cost+1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ roots) (Nat.le_succ _)
  have ch : cutoff (6*t*a*cost) n ≤ cutoff (6*t*(2*d)*(cost+1)) n :=
    (cutoff_le_iff hn).mpr (Nat.le_trans raw ((cutoff_le_iff hn).mp (Nat.le_refl _)))
  have upper := Nat.le_trans (Nat.mul_le_mul_right n (Nat.add_le_add_left ch t))
    (WindowPath.exponent p (Nat.succ_pos cost))
  apply Nat.le_of_mul_le_mul_right _ hn
  rw [Nat.mul_right_comm _ (ell n) n]
  apply Nat.le_trans (Nat.mul_le_mul_right _ upper)
  rw [Nat.mul_assoc (28*q)]
  exact Nat.le_trans (Nat.mul_le_mul_left (28*q) h) (Nat.le_of_eq (by ac_rfl))

theorem bound_roots (p : Parameters n φ q t d) (roots : a ≤ 2*d)
    (poly : steps*P ≤ n^C) (weight : cost*ell n ≤ D*n) :
    2^t * (2*(steps*P)+1)^(t+cutoff (6*t*a*cost) n) ≤ 2^(factor C D*q) := by
  let k := t+cutoff (6*t*a*cost) n
  have le : t ≤ k*ell n :=
    Nat.le_trans (Nat.le_add_right t _) (Nat.le_mul_of_pos_right _ (ell_pos _))
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) le)
    (Nat.pow_le_pow_left (base p.pos poly) k))
  rw [← Nat.pow_mul,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have size : k*ell n ≤ 28*(D+1)*q := charge p roots weight
  rw [show k*ell n + ell n*(C+2)*k = (C+3)*(k*ell n) by grind]
  exact Nat.le_trans (Nat.mul_le_mul_left _ size) (Nat.le_of_eq (by unfold factor; ac_rfl))

theorem bound (p : Parameters n φ q t d)
    (poly : steps*P ≤ n^C) (weight : cost*ell n ≤ D*n) :
    2^t * (2*(steps*P)+1)^(t+cutoff (6*t*d*cost) n) ≤ 2^(factor C D*q) :=
  bound_roots p (by omega) poly weight

end ThinMatmul.PathCount

namespace ThinMatmul.PathCount
open Lean.Grind Std Layer GradedExpansion WeightedScan
open WindowPower ScanCost WideList BlockVariance
open Population (ell)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {n φ q t d a C D steps cost : Nat}

/-- Apply the estimate to the actual prefix cache and selected terms. -/
theorem short (p : Parameters n φ q t d) (l : List (Step K S P))
    (bs : List (Band S A)) (all : Schedule S) (γ : A)
    (pos : 0 < γ) (gap : γ*(n:A)*(n:A) = (d:A))
    (h : Covered l bs) (last : ∀ b ∈ bs, b.hi ≤ l.length)
    (poly : l.length*P ≤ n^C) (weight : budget bs*ell n ≤ D*n)
    (s : Tuple S t) :
    let plan := checked l bs t γ n
    (plan.expand l.length s).length ≤ 2^(factor C D*q) ∧
    (∀ z ∈ plan.expand l.length s, z.depth = 0 ∨ plan.stored z.depth z.slot) ∧
    ∀ (x : Tuple S t → K) (y : K),
      Plan.sumOn (plan.expand l.length s)
        (fun z => cache l t x z.depth z.slot * (z.coeff * y)) =
          power (Layer.run l) t x s * y := by
  obtain ⟨len,ok⟩ := WindowPower.short l bs all t γ p.positive.1 pos gap h last s
  exact ⟨Nat.le_trans len (bound p poly weight),ok⟩

/-- All dyadic reader intervals and the transform tests can be paid
from the existing global variance budget. The comparison allows a
program that omits unneeded intervals. -/
theorem combined {I : Type} (hn : 513 ≤ n) (p : Parameters n φ q t d)
    (roots : a ≤ 2*d) (poly : steps*P ≤ n^C)
    (stages : List (List I)) (number : stages.length * sigma n ≤ D*n)
    (factors : stages.flatten.length ≤ D*n*d)
    (paid : cost ≤ (costs (ell n) (allCounts n)).sum +
      (transformTests d (sigma n) stages).sum) :
    2^t * (2*(steps*P)+1)^(t+cutoff (6*t*a*cost) n) ≤
      2^(factor C (528+24*D)*q) :=
  bound_roots p roots poly (Nat.le_trans (Nat.mul_le_mul_right (ell n) paid)
    (BlockVariance.combined hn p.positive.2.2 stages number factors))

end ThinMatmul.PathCount

namespace ThinMatmul.PathCount
open Lean.Grind Std Layer BlockVariance ReaderPolicy.DyadicBlock
open WindowPower (Band budget)
open Population (ell ell_pos)
universe u v r
variable {K : Type u} [CommRing K] {n φ q t d D : Nat}
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {I : Type r} {J S : Type}
    (ix : List I) (w : I → Budget K n d (Dyadic.level n) (ell n))
    (bias : I → Bias A) (h : I → Nat)

def readerTests := ix.flatMap fun i =>
  ((w i).setup.intervals (w i).cuts (bias i) (h i) (w i).hn (w i).hk).map Band.τ

def readerDepth := (ix.map fun i =>
  ((w i).setup.steps (w i).cuts (bias i) (h i) (w i).hn).length).sum

theorem reader_sum : (readerTests ix w bias h).sum =
    (costs (ell n) (ix.map (fun i => (parts (ell n) (w i).bands).length))).sum := by
  induction ix with
  | nil => rfl
  | cons i ix ih =>
    have b := (w i).budget (bias i) (h i)
    unfold budget at b
    unfold readerTests at ih ⊢
    rw [List.flatMap_cons,List.sum_append,ih,b,List.map_cons]
    rfl

variable (order : (ix.map (fun i => (w i).bands)).Perm
  (List.replicate 3 (splitBlocks n (Dyadic.level n) (sigma n) (ell n))).flatten)

include order in
theorem schedule : (ix.map (fun i => (parts (ell n) (w i).bands).length)).Perm
    (allCounts n) := by
  have hc := order.map fun bands => (parts (ell n) bands).length
  rw [List.map_map,List.map_flatten,List.map_replicate] at hc
  exact hc

include order in
theorem reader_depth (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d) :
    readerDepth ix w bias h ≤ n^16 := by
  have len : ix.length = (allCounts n).length := by
    simpa only [List.length_map] using (schedule ix w order).length_eq
  have many : ix.length ≤ n^2 := by
    have total := WindowPath.total hn
    have raw : (costs (ell n) (allCounts n)).sum ≤ 528*n :=
      Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) total
    rw [costs_sum,← len] at raw
    have := Nat.le_mul_of_pos_right (2*ix.length) (ell_pos n)
    have large := Nat.mul_le_mul_right n (show 264 ≤ n by omega)
    rw [Nat.pow_two]
    omega
  have depth : readerDepth ix w bias h ≤ ix.length*n^14 := by
    clear len many order
    induction ix with
    | nil => simp [readerDepth]
    | cons i ix ih =>
      unfold readerDepth at ih ⊢
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,(w i).depth,Nat.add_comm]
      have small := Population.ell_small (n := n) (by omega)
      exact Nat.add_le_add ih ((w i).prefix_depth p.shapes.2.1 (by omega))
  exact Nat.le_trans depth (Nat.le_trans (Nat.mul_le_mul_right _ many)
    (Nat.le_of_eq (Nat.pow_add n 2 14).symm))

include order in
theorem budget_actual (hn : 513 ≤ n) (hd : 0 < d)
    (stages : List (List J)) (number : stages.length * sigma n ≤ D*n)
    (factors : stages.flatten.length ≤ D*n*d) (bs : List (Band S A))
    (assigned : (bs.map Band.τ).Perm
      (readerTests ix w bias h ++ transformTests d (sigma n) stages)) :
    budget bs*ell n ≤ (528+24*D)*n := by
  have perm := (schedule ix w order).map (fun r => 2*ell n + 16*r)
  rw [budget,assigned.sum_nat,List.sum_append,reader_sum,costs,perm.sum_nat]
  exact BlockVariance.combined hn hd stages number factors

end ThinMatmul.PathCount

namespace ThinMatmul.PathCount
open Lean.Grind Std Layer BlockVariance ReaderPolicy.DyadicBlock
open WindowPower (Band budget)
open Population (ell)
open ScanCost (cutoff)
universe u v r
variable {K : Type u} [CommRing K] {n φ q t d a C D E steps P : Nat}
    {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {I : Type r} {J S : Type}

/-- Count paths after the three dyadic reader traversals and the
transform stages. Only nonreader step counts and the predecessor
bound remain as separate polynomial estimates. -/
theorem actual (hn : 513 ≤ n) (p : WideList.Parameters n φ q t d)
    (roots : a ≤ 2*d)
    (ix : List I) (w : I → Budget K n d (Dyadic.level n) (ell n))
    (bias : I → Bias A) (h : I → Nat)
    (order : (ix.map (fun i => (w i).bands)).Perm
      (List.replicate 3 (splitBlocks n (Dyadic.level n) (sigma n) (ell n))).flatten)
    (stages : List (List J)) (number : stages.length * sigma n ≤ D*n)
    (factors : stages.flatten.length ≤ D*n*d) (bs : List (Band S A))
    (assigned : (bs.map Band.τ).Perm
      (readerTests ix w bias h ++ transformTests d (sigma n) stages))
    (other : steps ≤ readerDepth ix w bias h + n^C) (pred : P ≤ n^E) :
    2^t * (2*(steps*P)+1)^(t+cutoff (6*t*a*budget bs) n) ≤
      2^(factor (max 16 C+1+E) (528+24*D)*q) := by
  have weight := budget_actual ix w bias h order hn p.positive.2.2 stages number factors bs assigned
  have depth := reader_depth ix w bias h order hn p
  apply bound_roots p roots _ weight
  rw [Nat.pow_add,Nat.pow_succ]
  apply Nat.mul_le_mul _ pred
  have left := Nat.le_trans depth (Nat.pow_le_pow_right p.positive.1 (Nat.le_max_left 16 C))
  have right := Nat.pow_le_pow_right p.positive.1 (Nat.le_max_right 16 C)
  exact Nat.le_trans other (Nat.le_trans (Nat.add_le_add left right)
    (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ p.pos))

end ThinMatmul.PathCount
