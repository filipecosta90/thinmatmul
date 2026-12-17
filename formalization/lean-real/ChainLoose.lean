import ChainNearlySteps
import ChainMatrix
import VectorBranchGrade

/-! Compile the graded history selector with an explicit polynomial
allowance. No competing bank is allocated outside the padded slots. -/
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

open PackedFourier (played)
open GroupSize (joined)

include small in
set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem graded_ready (hm : 1001 ≤ M) :
    b.Ready R (Group.direct (K R.1)) 7 (Initial.width n) (2^(M*d)) (n^29)
      (ChainRows.packing n d (paddedAt w) (fun _ => loose n M)) true := by
  intro s t bs U W π E g mem I V seen
  dsimp only
  intro reg pre post i j
  have h₀ := b.path.built
  have hn := h₀.hn
  have pos := b.suffix_positive R _ post
  have start := (joined ..).mp reg
  have stop := (joined π W E).mpr ⟨start.1.group g,start.2⟩
  have hl := b.belongs (batches bs)
    (List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem)
  have good := (a.each (by omega) h₀.hm h₀.hd h₀.hu hl).1
  let r := b.arrays R.1
  let reader := Group.direct (K R.1)
  have p₀ : 0 < n^50 := Nat.pow_pos (by omega)
  have lim := b.loose_steps hm hl
  have depth := b.steps hm hl
  have x := VectorBranch.gradedX b.path.built R g p₀ hl small r I (loose n M) rfl
    (b.residue_fits seen) lim lim
  have y := VectorBranch.right b.path.built R g p₀ hl small r I (2^(M*d))
    (loose n M) (b.fits hm seen) depth
  have z := VectorBranch.out b.path.built R g p₀ hl small r I (2^(M*d))
    (loose n M) (b.fits hm seen) depth
  have active := Arrays.active_played b.path.built R g p₀ hl small reader r rfl (b.width hm)
    (loose n M) good x y z
  let f := played g I p₀ good (padded_group R _ hl) reader
  have room := b.padded_room R _ reg pre ((PackedFourier.carry π E V f).thenDo post)
  exact Arrays.carry π E V f i j _ room stop pos active

end
end ThinMatmul.BudgetTransfer.Packed
