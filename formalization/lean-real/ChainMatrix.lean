import ChainPlainDirect

/-! For the direct reader the right and output history sums are
unconditional. The only remaining graded stage is on the first leg. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra IntegralLayers
open IntegralAlgebra.Initial (width matrixRows MatrixSlot)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt charge)
open PackedBranch (Group Job Shapes batches)
open PackedFourier (Ticket loan)
open SingleRun (Three transforms)
open ShortListScale (Φ)
open RunLoans (final)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M C Q p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n) (reader : Group.Reader (K R.1))

def MatrixHistory (M : ℕ) : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → GroupSize.Regular U →
    0 < SingleRun.issued n I (batches bs) →
    let pos : 0 < n^50 := Nat.pow_pos (by have := b.path.built.hn; omega)
    xStages b.path.built R g pos hl small (Group.direct _) (b.arrays R.1) I (stageLimit n M)

theorem of_matrix (hm : 1001 ≤ M) (h : b.MatrixHistory R small M) :
    b.HistorySums R small (Group.direct _) M := by
  intro t bs U W g hl I seen reg copies pos
  let r := b.arrays R.1
  have fit := b.fits hm seen
  have depth := b.steps hm hl
  exact ⟨h g hl I seen reg copies,
    VectorBranch.right b.path.built R g pos hl small r I _ _ fit depth,
    VectorBranch.out b.path.built R g pos hl small r I _ _ fit depth⟩

end
end ThinMatmul.BudgetTransfer.Packed

namespace ThinMatmul.BudgetTransfer
open SmoothOrders (Reserved needed lengthAt choices maxBits commonBits)
open ShortListScale (Φ)

/-- Only the matrix map before the packed column transforms. -/
def MatrixHistories : Prop :=
  ∃ L M N : ℕ, 184801 ≤ L ∧ 1001 ≤ M ∧
    ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ z, let a := traces hn d z
         Nonempty (Packed L a) → ∃ b : Packed L a,
          ∀ (p : choices n) (m : ℕ) (w : needed n a.lists → ℕ),
          ∀ (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p.val m w)
            (small : m ≤ 2^commonBits n), b.MatrixHistory R small M

theorem groups_of_matrix (h : MatrixHistories) : GroupEvaluation := by
  obtain ⟨L,M,N,hl,hm,ok⟩ := h
  apply groups_of_histories
  refine ⟨L,M,N,hl,hm,?_⟩
  intro n hn ge d hd hu z a v
  obtain ⟨b,hb⟩ := ok n hn ge d hd hu z v
  exact ⟨b,fun p m w R size => ⟨_,b.of_matrix R size hm (hb p m w R size)⟩⟩

theorem construction_of_matrix (h : MatrixHistories) : Construction :=
  construction_of_groups (groups_of_matrix h)

end ThinMatmul.BudgetTransfer
