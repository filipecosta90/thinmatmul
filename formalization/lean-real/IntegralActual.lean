import IntegralPackedChain
import RunTicket

/-! The paid three-run dimensions give one common rank bound for all
the integral localizations. Only the entries of the maps vary with
the selected smooth orders. -/
namespace ThinMatmul.IntegralAlgebra
open MultiTensor SmoothOrders PackedFourier BudgetTransfer
open PackedBranch (Shapes)
open Population (ell r)
open SingleRun (Three transforms)
open RunLoans (Tickets CoreResult final)
noncomputable section
variable {μ : ℕ}
variable {n d C m p H : ℕ} {a : Three n d μ}
  {ts us vs : List Ticket} {F G : Shapes (2*d)} {w : needed n a.lists → ℕ}

def entries (C n d : ℕ) := 2^(2*C*d*(r n*ell n)*ell n)
def products (C n d : ℕ) :=
  entries C n d * 2^(C*d) * 2^(C*d) * 2^(C*d) * reservation n (2^n)^(2*d)

namespace Prepared
variable (b : Prepared n d μ a (ts ++ us ++ vs) F G)
  (R : Reserved n H (lengthAt n a.lists) p m w)
  (result : CoreResult C a) (tickets : Tickets a ts us vs)

include result tickets in
theorem balance (i : Fin 3) :
    final C a i ≤ roll n (RunLoans.initial C d) (ts ++ us ++ vs) i :=
  le_of_eq (congrFun (result.2 ts us vs tickets).2.2.symm i)

def actual_rank :
    Rank (OuterBlocks.simultaneous (K R.1) (actualCopies C a)
      (final C a 1) (final C a 2) (final C a 0)) :=
  b.rank R (entries C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0)

theorem actual_terms :
    (b.actual_rank R result tickets).terms = products C n d :=
  b.rank_terms R (entries C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0)

private theorem side {x : ℕ} (xp : 0 < x)
    (lo : |Real.logb 2 x - n*(d:ℝ)| ≤ 2*(C:ℝ)*d) :
    2^(n*d) ≤ x * 2^(2*C*d) := by
  have eq : Real.logb 2 2 = 1 := by
    rw [Real.logb,div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have e : (2:ℝ)^(n*d) ≤ (x:ℝ)*2^(2*C*d) := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,eq]
    push_cast
    linarith only [(abs_le.mp lo).1]
  exact_mod_cast e

theorem _root_.ThinMatmul.RunLoans.Result.core {a : Three n d 0}
    (h : RunLoans.Result C a) : CoreResult C a := by
  refine ⟨⟨h.1.xp,h.1.yp,h.1.kp,?_⟩,h.2⟩
  rw [pow_add]
  exact Nat.mul_le_mul (side h.1.xp h.1.rows) (side h.1.yp h.1.cols)

private theorem scale_size (C n d x y I : ℕ)
    (hI : entries C n d ≤ 2^(10264*d)*I)
    (hxy : 2^(n*d+n*d) ≤ (x*2^(2*C*d))*(y*2^(2*C*d))) :
    products C n d ≤ I*(x*y) * 2^((7*C+10266)*d) := by
  have base : reservation n (2^n) ≤ 2^(n+1) := by
    unfold reservation
    rw [pow_succ 2 n,Nat.mul_two]
    exact Nat.add_le_add_left (Nat.div_le_self ..) _
  have pad : reservation n (2^n)^(2*d) ≤ (x*2^(2*C*d))*(y*2^(2*C*d))*2^(2*d) := by
    refine (Nat.pow_le_pow_left base _).trans ?_
    rw [← pow_mul,show (n+1)*(2*d) = n*d+n*d+2*d by ring,pow_add]
    exact Nat.mul_le_mul_right _ hxy
  unfold products
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ hI))) pad).trans_eq ?_
  rw [show (7*C+10266)*d = 10264*d+C*d+C*d+C*d+2*C*d+2*C*d+2*d by ring]
  simp only [pow_add]
  ac_rfl

include b result in
theorem product_bound (hk : 10504 ≤ C) :
    (products C n d : ℝ) ≤
      area (actualCopies C a) (final C a 1) (final C a 2) * factor (7*C+10266) d := by
  have hn := b.hn
  have start : 2^(21008*d*(r n*ell n)*ell n) ≤ entries C n d :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega : 21008 ≤ 2*C))))
  have hi : entries C n d ≤ 2^(10264*d)*actualCopies C a :=
    (SingleRun.initial_copies a (by omega) b.hm b.hd b.hu start).2
  have e := scale_size _ _ _ _ _ _ hi result.1.sides
  unfold area factor
  rw [show 7*(C:ℝ)+10266 = ((7*C+10266 : ℕ) : ℝ) by push_cast; rfl,
    ← Nat.cast_mul (7*C+10266) d,Real.rpow_natCast]
  exact_mod_cast e

theorem actual_size (hk : 10504 ≤ C) :
    ((b.actual_rank R result tickets).terms : ℝ) ≤
      area (actualCopies C a) (final C a 1) (final C a 2) * factor (7*C+10266) d := by
  rw [actual_terms]
  exact b.product_bound result hk


open GroupedCopies (Target)
open StoppedList (Input)

open Layer IntegralLayers

set_option maxHeartbeats 800000 in
/-- The contraction in the sparse one-factor certificate, using the
actual terminal sizes. Each program only has to realize its own rows. -/
theorem actual_valid {J S U W : Type} [DecidableEq U] [DecidableEq W] {P Q B : ℕ}
    (layout : WindowPower.Unpadded.Layout J S)
    (X : StepList R.1 S P) (Y : StepList R.1 U Q) (Z : StepList R.1 W B)
    (key : J → Option (Input (actualCopies C a) (final C a 1) (final C a 2)))
    (loadY : Input (actualCopies C a) (final C a 2) (final C a 0) → U)
    (loadZ : Input (actualCopies C a) (final C a 1) (final C a 0) → W)
    (ports : Fin (b.actual_rank R result tickets).terms → S × U × W)
    (leftOk : ∀ i w,
      Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i) (ports w).1 =
        (b.actual_rank R result tickets).formula.maps.left i
          ((b.actual_rank R result tickets).wires.get w))
    (rightOk : ∀ j w,
      Layer.run (raw Y) ((extension R.1).h.map ∘ Transpose.basis (loadY j)) (ports w).2.1 =
        (b.actual_rank R result tickets).formula.maps.right j
          ((b.actual_rank R result tickets).wires.get w))
    (outOk : ∀ o w,
      Layer.run (raw Z) ((extension R.1).h.map ∘ Transpose.basis (loadZ o)) (ports w).2.2 =
        (b.actual_rank R result tickets).formula.maps.out o
          ((b.actual_rank R result tickets).wires.get w))
    (i : Input (actualCopies C a) (final C a 1) (final C a 2))
    (j : Input (actualCopies C a) (final C a 2) (final C a 0))
    (o : Input (actualCopies C a) (final C a 1) (final C a 0)) :
    contraction ((List.finRange (b.actual_rank R result tickets).terms).map ports)
      (Layer.run (raw X) ((extension R.1).h.map ∘ PowerDigits.start layout key i))
      (Layer.run (raw Y) ((extension R.1).h.map ∘ Transpose.basis (loadY j)))
      (Layer.run (raw Z) ((extension R.1).h.map ∘ Transpose.basis (loadZ o))) =
        (extension R.1).h.map ((tower m).D.embed ((Target (actualCopies C a) (final C a 1) (final C a 2) (final C a 0)).coeff i j o)) :=
  b.valid R (entries C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0)
    layout X Y Z key loadY loadZ ports leftOk rightOk outOk i j o

include b result tickets in
/-- All prime choices have the same terminal dimensions and product
count. The exponent of each multiplier can be chosen after the
reserved transforms have been fixed. -/
theorem actual_simultaneous (hk : 10504 ≤ C) :
    ∃ (m : choices n → ℕ) (w : choices n → needed n a.lists → ℕ),
      (∀ p, Reserved n (2^maxBits n) (lengthAt n a.lists) p.val (m p) (w p)) ∧
      (∀ p, m p ≤ 2^commonBits n) ∧
      (∀ p, let f := charge (paddedAt (w p))
            ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) ∧
      (∀ p, ∃ hm : 0 < m p,
        ∃ T : Rank (OuterBlocks.simultaneous (K hm) (actualCopies C a)
          (final C a 1) (final C a 2) (final C a 0)), T.terms = products C n d) ∧
      (products C n d : ℝ) ≤ area (actualCopies C a) (final C a 1) (final C a 2) *
        factor (7*C+10266) d ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        ∃ c : choices n → ℤ, (∑ j, ((m j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*ell n + 2*(commonBits n * E)) := by
  obtain ⟨m,w,spec,size,num,rank,coeff⟩ :=
    b.simultaneous (entries C n d) (RunLoans.initial C d)
      (le_refl (actualCopies C a)) (balance result tickets 1)
      (balance result tickets 2) (balance result tickets 0)
  exact ⟨m,w,spec,size,num,rank,b.product_bound result hk,coeff⟩

end Prepared
end
end ThinMatmul.IntegralAlgebra
