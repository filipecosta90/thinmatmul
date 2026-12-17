import ChainCharts
import ChainWide

/-! The logarithmic charge per physical block implies the linear
allowance at the stopping theorem. We prove this implication both for
the direct reader and for changes of the local split basis. A change
of basis also needs the corresponding two vector maps. -/
namespace ThinMatmul.BudgetTransfer
open ChainRows IntegralAlgebra
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge choices)
open PackedBranch (Group Job Shapes batches)
open PackedFourier (loan)
open SingleRun (Three transforms)
open ShortListScale (Φ)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C p m : ℕ} {a : Three n d μ}

namespace Packed
variable (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n)
  (reader : Group.Reader (K R.1))

def Windows : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (_hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → GroupSize.Regular U →
    0 < SingleRun.issued n I (batches bs) →
    Prefix.Models n d reader (quotient n I bs)
      (Nat.pow_pos (by have := b.path.built.hn; omega)) g

def Companions (M : ℕ) : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → GroupSize.Regular U →
    0 < SingleRun.issued n I (batches bs) →
    let pos : 0 < n^50 := Nat.pow_pos (by have := b.path.built.hn; omega)
    yStages b.path.built R g pos hl small reader (b.arrays R.1) I (2^(M*d)) (stageLimit n M) ∧
    zStages b.path.built R g pos hl small reader (b.arrays R.1) I (2^(M*d)) (stageLimit n M)

theorem direct_vectors (hm : 1001 ≤ M) : b.Companions R small (Group.direct _) M := by
  intro t bs U W g hl I seen _ _ pos
  have fit := b.fits hm seen
  have depth := b.steps hm hl
  exact ⟨VectorBranch.right b.path.built R g pos hl small _ I _ _ fit depth,
    VectorBranch.out b.path.built R g pos hl small _ I _ _ fit depth⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1600000 in
theorem window_active (hm : 1001 ≤ M)
    (x : b.Windows R reader) (v : b.Companions R small reader M) :
    b.ActiveGroups R reader (2^(M*d)) (due n d M (paddedAt w)) (n^210) := by
  intro s bs U W g hl I seen reg positive
  have hn := b.path.built.hn
  let pos : 0 < n^50 := Nat.pow_pos (by omega)
  have good := (a.each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu hl).1
  have blocks := (x g hl I seen reg positive).blocks hn b.path.built.hu small
    (b.arrays R.1).dx (fan_of_wide hn)
  have start := Prefix.from_blocks b.path.built R g pos hl small reader (b.arrays R.1) rfl
    I _ _ (Prefix.within (A:=39) (M:=M) b seen (by omega)) blocks
  obtain ⟨y,z⟩ := v g hl I seen reg positive
  have fan := (Initial.width_bound hn).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 31 ≤ 210))
  exact Arrays.active_played b.path.built R g pos hl small reader (b.arrays R.1) rfl
    (b.width hm) (stageLimit n M) good start y z fan

end Packed
end
end ThinMatmul.BudgetTransfer
