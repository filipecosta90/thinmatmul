import ChainPlainActiveGroup
import ChainHistory

/-! Stage sums for the three ungraded arrays. The input placements
alone ensure enough working space for the active ranks. -/
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra GroupSize
open SmoothOrders (Reserved lengthAt maxBits needed commonBits paddedAt)
open PackedBranch (Group Job Shapes batches config)
open PackedFourier (Ticket loan played)
open SingleRun (Three)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d L M p m : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n) (reader : Group.Reader (K R.1))

def VectorHistory (M : ℕ) : Prop :=
  ∀ {t : ℕ} {bs : List (List Job)} {U W : Shapes t}
      (g : Group t (n^50) bs (loan t n) U W) (hl : batches bs ∈ a.lists) (I : ℕ),
    Occurs g b.path.built.path → Regular U →
    0 < SingleRun.issued n I (batches bs) →
    let pos : 0 < n^50 := Nat.pow_pos (by have := b.path.built.hn; omega)
    plainStages b.path.built R g pos hl small reader (b.arrays R.1 false) I (2^(M*d)) (stageLimit n M) ∧
    yStages b.path.built R g pos hl small reader (b.arrays R.1 false) I (2^(M*d)) (stageLimit n M) ∧
    zStages b.path.built R g pos hl small reader (b.arrays R.1 false) I (2^(M*d)) (stageLimit n M)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem ready_plain (hm : 1001 ≤ M) (h : b.VectorHistory R small reader M) :
    b.Ready R reader 7 (2^(M*d)) (2^(M*d)) (n^29) (carried (due n d M (paddedAt w))) false := by
  intro s t bs U W π E g mem I V seen
  dsimp only
  intro reg _ post i j
  have h₀ := b.path.built
  have hn := h₀.hn
  have pos := b.suffix_positive R _ post
  have start := (joined ..).mp reg
  have stop := (joined π W E).mpr ⟨start.1.group g,start.2⟩
  have hl := b.belongs (batches bs)
    (List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem)
  have good := (a.each (by omega) h₀.hm h₀.hd h₀.hu hl).1
  obtain ⟨x,y,z⟩ := h g hl I seen start.1 pos.copies
  have active := Arrays.active_ungraded b.path.built R g
    (Nat.pow_pos (by omega)) hl small reader (b.arrays R.1 false) (b.width hm)
    (stageLimit n M) good x y z rfl
  let f := played g I (Nat.pow_pos (by omega : 0 < n)) good (padded_group R _ hl) reader
  have room := i.fits (MultiState.Config.distinct _)
  exact Arrays.carry π E V f i j _ room stop pos active

end
end ThinMatmul.BudgetTransfer.Packed
