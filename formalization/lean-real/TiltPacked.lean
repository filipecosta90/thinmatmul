import TiltAreaTotal
import TiltChoice
import WideInput
import PackedRows

/-! From a single choice of orientations to all integral localizations.
The copies, payment schedules and program sizes refer to that same choice. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale SmoothOrders SingleRun
open RunLoans (CoreResult DimensionsAt tiltBits final finalArea)
open Population (ell r)
noncomputable section
variable {n d M L C : ℕ} {ρ : ℝ}

def padLimit (n d M C : ℕ) : ℝ :=
  if M = 0 then Real.exp ((C:ℝ)*Φ n) else widePad n d M

theorem pad_le (hn : 0 < n) (hc : 20002 ≤ C) :
    widePad n d M ≤ padLimit n d M C := by
  unfold padLimit
  split
  · subst M
    have h : (n-1)/n = 0 := Nat.div_eq_of_lt (by omega)
    have eq : tiltBits n d 0 + 2*Φ n = 20002*Φ n := by
      simp only [tiltBits,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add,h]
      ring
    unfold widePad
    rw [eq,← Real.log_le_iff_le_exp (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have e : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have f : (20002:ℝ) ≤ C := by exact_mod_cast hc
    push_cast
    exact (mul_le_of_le_one_right (by positivity) e).trans (mul_le_mul_of_nonneg_right f (by positivity))
  · exact le_rfl

def AdaptiveRows (L C : ℕ) : Prop :=
  ∀ {n d : ℕ} {hn : 513 ≤ n} (z : Adaptive),
    let a := Adaptive.traces hn d z
    CoreResult L a → n*r n*ell n ≤ d → d ≤ n^5 →
    ∃ b : Packed L a false,
      ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
      ∀ R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w,
      m ≤ 2^commonBits n →
      (let f := charge (paddedAt w)
       ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d)) →
      ∃ reader, ∃ v : Readers R.1 n d C (Packed.space L n d) (b.formula R reader), v.Small

def AdaptiveConstruction (δ : ℝ) (L C : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : ℝ, δ ≤ ρ → ρ ≤ 1-δ → ∀ _hn : 513 ≤ n, ∀ M : ℕ, M^2 ≤ n →
    ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∃ a : Three n d M, DimensionsAt ρ L a ∧
      Fits (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) ∧
      SmallSeeds a (actualCopies L a) (final L a 1) (final L a 2) (final L a 0)
        C (C*n) (padLimit n d M C)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1500000 in
theorem build_adaptive (h₀ : 0 < ρ) (h₁ : ρ ≤ 1/2) (hk : 184921 ≤ L)
    (hc : 2*(7*L+10267+2) ≤ C) (provide : AdaptiveRows L C) :
    AdaptiveConstruction ρ L C := by
  obtain ⟨N,choose⟩ := RunLoans.choose_traces h₀ h₁ hk
  refine ⟨N,?_⟩
  intro n large τ lo hi hn M hm d hd hu
  obtain ⟨z,rfl,g⟩ := choose n large τ lo hi hn M hm
  let a := Adaptive.traces hn d z
  obtain ⟨paid,est,fin,fit⟩ := g d hd hu
  have bound := (RunLoans.tilt_area (z:=z) hn hd hu (le_trans (by decide : 10504 ≤ 184921) hk) paid fin).2.2
  have depth : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  obtain ⟨b,make⟩ := provide (hn:=hn) z paid depth hu
  refine ⟨a,est,⟨b.positive,est.pos 0,fit⟩,?_⟩
  intro p m w R small ord
  obtain ⟨reader,v,bits⟩ := make p m w R small ord
  have cap : Packed.space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) *
      2^(tiltBits n d (z.M n)+2*Φ n) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ (2^_)]
    apply RunLoans.tilt_padded hn hu _ bound
    unfold reservation
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  exact b.seed_with R reader hc (le_min_iff.mp fit).1 cap (Nat.two_pow_pos _)
    (pad_le (Nat.lt_of_lt_of_le (by decide : 0 < 513) hn) (by
      exact le_trans (by decide : 20002 ≤ 2*(0+10267+2))
        ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le (7*L)) _) _)).trans hc))) v bits

end
end ThinMatmul.BudgetTransfer
