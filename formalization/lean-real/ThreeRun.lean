import IntegralRank
import RunAreaTotal

/-! The packing lemma for equal outer exponents and zero tilt. The same
jobs provide the rank, the issued copies and all three dot sizes.
The number of padded slots is an integer count, independent of any
choice of sparse program for evaluating the maps. -/
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralList GroupedCopies ShortListScale
open RunLoans (final Result initialSlots finalArea paddedSlots)
open SingleRun (Three)
open ClockPlan (Realization)
open Population (r ell)
open Real (logb)
noncomputable section
variable {μ : ℕ}
variable {n d C I x y k : ℕ} {a : Three n d 0}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

/-- Data of a three-run realization. No linear work bound is
assumed or asserted here. In particular the slot bound counts a
layout and does not by itself give a program on those slots. -/
structure Packed (C : ℕ) (a : Three n d μ) (plain : Bool := true) where
  path : Realization a
  enough : 184801 ≤ C
  paid : RunLoans.CoreResult C a
  special : plain = true →
    Dots n d (final C a 1) (final C a 2) (final C a 0) (2*(C:ℝ)) ∧
    initialSlots C n d ≤ 2^(20000*Φ n)*finalArea C a

namespace Packed

theorem positive {a : Three n d μ} {plain : Bool} (p : Packed C a plain) :
    0 < actualCopies C a :=
  let b := p.path.built
  (run_bounds_general b.hm b.hn (le_trans (by decide) p.enough) b.hd b.hu a).1

variable (p : Packed C a)
include p

theorem dots :
    Dots n d (final C a 1) (final C a 2) (final C a 0) (2*(C:ℝ)) := (p.special rfl).1

theorem start : initialSlots C n d ≤ 2^(20000*Φ n)*finalArea C a := (p.special rfl).2

theorem counts :
    0 < actualCopies C a ∧
    |logb 2 (actualCopies C a) - 2*C*d*scale n| ≤ 10264*d ∧
    Dots n d (final C a 1) (final C a 2) (final C a 0) (2*(C:ℝ)) := by
  have b := p.path.built
  obtain ⟨pos,lo,hi⟩ := run_bounds b.hn (le_trans (by decide) p.enough) b.hd b.hu a
  refine ⟨pos,?_,p.dots⟩
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) d]

theorem pad {R : ℕ} (hr : n^20*R ≤ (n^20+1)*2^n) :
    paddedSlots C n d R ≤ finalArea C a * 2^(20002*Φ n) := by
  rw [Nat.mul_comm (finalArea C a)]
  exact RunLoans.padded_area p.path.built.hn p.path.built.hu hr p.start

theorem rank :
    ∃ r e, ∃ F : ListForm ℤ (Target (actualCopies C a)
      (final C a 1) (final C a 2) (final C a 0)) r e,
      F.multiple id 1 ∧ (r:ℝ) ≤
        area (actualCopies C a) (final C a 1) (final C a 2) * factor (7*C+15208) d :=
  three_run_rank (le_trans (by decide) p.enough) p.path p.paid

end Packed

theorem packing (hk : 184801 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
      ∃ z, Nonempty (Packed C (traces hn d z)) := by
  obtain ⟨N,h⟩ := RunLoans.actual_area hk
  refine ⟨N,?_⟩
  intro n big hn d hd hu
  obtain ⟨z,hz,slots⟩ := h n big hn d hd hu
  have e : n*r n*ell n ≤ d := by
    rw [mul_assoc]
    exact hd
  obtain ⟨b⟩ := ClockPlan.realize hn e hu z
  exact ⟨z,⟨b,hk,hz.core,fun _ => ⟨hz.1,slots⟩⟩⟩

/-- An integer bilinear formula with the rank and dimensions of
E.4. Each choice is uniform over coefficient fields. -/
theorem three_runs (hk : 184801 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∃ F : Formula, F.Valid ∧ 0 < F.I ∧
      |logb 2 F.I - 2*C*d*scale n| ≤ 10264*d ∧
      Dots n d F.x F.y F.k (2*(C:ℝ)) ∧
      (F.t:ℝ) ≤ area F.I F.x F.y * factor (7*C+15208) d ∧
      ∀ R : ℕ, n^20*R ≤ (n^20+1)*2^n →
        paddedSlots C n d R ≤ F.I*F.x*F.y * 2^(20002*Φ n) := by
  obtain ⟨N,h⟩ := packing hk
  refine ⟨max N 513,?_⟩
  intro n hn d hd hu
  obtain ⟨z,⟨p⟩⟩ := h n (by omega) (by omega) d hd hu
  obtain ⟨r,e,F,ok,size⟩ := p.rank
  exact ⟨⟨_,_,_,_,r,e,F⟩,ok,p.counts.1,p.counts.2.1,p.counts.2.2,size,fun _ => p.pad⟩

end
end ThinMatmul.BudgetTransfer
