import ChainMatrix
import ChainStageSingle

/-! A polynomial matrix fan-in for the history sums can exceed the
Fourier fan-in. The same budget suffices, since only the width of
the stored factors changes. The vector legs still use the direct
reader and hence need no per-block hypothesis. -/
namespace ThinMatmul.BudgetTransfer
open ChainRows IntegralAlgebra
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge choices)
open PackedBranch (Group Job Shapes batches)
open PackedFourier (loan)
open SingleRun (Three transforms)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}

namespace Packed

variable {n d L M C P p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n)

/-- Compile each block of an actual group separately. Its budget can
depend on the block and the surrounding group. -/
def WideBlocks (M P : ℕ) : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (_hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → GroupSize.Regular U →
    0 < SingleRun.issued n I (batches bs) →
    let pos : 0 < n^50 := Nat.pow_pos (by have := b.path.built.hn; omega)
    ∃ fee, Prefix.Within fee bs (stageLimit n M) ∧
      Prefix.Blocks n d 7 P (n^29) (b.arrays R.1).sx fee
        (Group.direct (K R.1)) (quotient n I bs) pos g

include small in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem wide_active (hm : 1001 ≤ M) (hp : Initial.width n ≤ P)
    (h : b.WideBlocks R M P) :
    b.ActiveGroups R (Group.direct _) (2^(M*d)) (due n d M (paddedAt w)) P := by
  intro t bs U W g hl I seen reg copies
  have hn := b.path.built.hn
  have good := (a.each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu hl).1
  let pos : 0 < n^50 := Nat.pow_pos (by omega)
  let r := b.arrays R.1
  have fit := b.fits hm seen
  have depth := b.steps hm hl
  obtain ⟨fee,enough,ok⟩ := h g hl I seen reg copies
  have x := Prefix.from_blocks b.path.built R g pos hl small (Group.direct _) r rfl
    I fee (stageLimit n M) enough ok
  have y := VectorBranch.right b.path.built R g pos hl small r I (2^(M*d))
    (stageLimit n M) fit depth
  have z := VectorBranch.out b.path.built R g pos hl small r I (2^(M*d))
    (stageLimit n M) fit depth
  exact Arrays.active_played b.path.built R g pos hl small (Group.direct _)
    r rfl (b.width hm) (stageLimit n M) good x y z hp

include small in
theorem wide_loaders
    (order : let f := charge (paddedAt w)
             ((transforms n a.lists).map f).sum + 2*d*(f (2^n)+f (2^(n+1))) ≤ 11620*(n*d))
    (hm : 1001 ≤ M) (hc : 2*(36*M+120100)+8 ≤ C/2)
    (hp : Initial.width n ≤ P) (fan : P ≤ n^C)
    (h : b.WideBlocks R M P) :
    Nonempty (Loaders b R (Group.direct _) C) :=
  b.loaders R _ (b.ready_of_active_width R _ (by omega) fan (b.wide_active R small hm hp h))
    (b.chain_paid (paddedAt w) order (fun _ => stageLimit n M) hm hc
      (fun _ _ => ⟨le_rfl,le_rfl,le_rfl⟩))

end Packed

/-- Only the implementation of the direct reader's individual matrix
blocks remains. The width allows a schedule of fan-in n⁵ · n¹⁹². -/
def WideBlockEvaluation : Prop :=
  ∃ L M N : ℕ, 184801 ≤ L ∧ 1001 ≤ M ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w,
            m ≤ 2^commonBits n → b.WideBlocks R M (n^210)

theorem fan_of_wide {n : ℕ} (hn : 513 ≤ n) : n^5*n^192 ≤ n^210 := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

private theorem budget (x y : ℕ) : ∃ C, x ≤ C ∧ y ≤ C/2 := ⟨x+2*y,by omega,by omega⟩

set_option maxRecDepth 6000 in
theorem groups_of_wide (h : WideBlockEvaluation) : GroupEvaluation := by
  obtain ⟨L,M,N,hl,hm,ok⟩ := h
  obtain ⟨C,c₁,hc⟩ := budget (2*(7*L+10267+2)) (2*(36*M+120100)+8)
  refine ⟨L,C,N,hl,c₁,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b,hb⟩ := ok n hn ge d hd hu z v
  refine ⟨b,?_⟩
  intro p m w R small order
  have hp := (Initial.width_bound ge).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 31 ≤ 210))
  have fan : n^210 ≤ n^C := Nat.pow_le_pow_right (by omega) (by omega)
  exact ⟨_,b.wide_loaders R small order hm hc hp fan (hb p m w R small)⟩

theorem construction_of_wide (h : WideBlockEvaluation) : Construction :=
  construction_of_groups (groups_of_wide h)

end
end ThinMatmul.BudgetTransfer
