import SeedWalk
import SeedCarry
set_option maxRecDepth 6300
set_option maxHeartbeats 2400000
namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows GroupSize
open IntegralAlgebra (K Prepared padded_group)
open IntegralAlgebra.Initial (width radius reserve)
open SmoothOrders (Reserved lengthAt maxBits needed)
open PackedFourier (Ticket trace played loan)
open PackedBranch (Group Job Shapes batches)
open SingleRun (Three)
open ShortListScale (Φ)
open PackedBranch.Parallel (Flow)
open scoped ThinMatmul.ChainRows.MoverEq
open ChainRows.Runtime
attribute [local csimp] Runtime.updates Runtime.returned Runtime.paid Runtime.run_eq Runtime.width_eq Runtime.storage_eq
variable {μ : ℕ} {plain : Bool}
variable {n d L C Q m p : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (pick : Flow.Crop.Selector (K R.1))

def Pending (C P Q B : ℕ) (fee : Ticket → Limit) (track : Bool := true) : Type :=
  Assemble.Steps (b.arrays R.1 track) (2*d) n d C P Q B fee (b.source R) (finalTensor (L:=L) R) b.tickets b.path.built.path
    (by have := b.path.built.hn; omega)
    (fun l h => (a.each (by have := b.path.built.hn; omega) b.path.built.hm
      b.path.built.hd b.path.built.hu (b.belongs l h)).1)
    (fun l h => padded_group R l (b.belongs l h)) (Flow.Crop.reader pick)

def launch {P : ℕ} {fee : Ticket → Limit} (hc : 110 ≤ C) (fan : P ≤ n^C)
    (ok : b.CompiledGroups R (Flow.Crop.reader pick) Q fee P) :
    b.Pending R pick C (n^C) Q (bitCap n C) (carried fee) := by
  letI : DecidableEq (b.arrays R.1).X := inferInstanceAs (DecidableEq (IntegralAlgebra.Initial.MatrixSlot L n d))
  letI : DecidableEq (Prepared.RootSlot L n b.roots) := fun x y => decidable_of_iff _ (IntegralAlgebra.RootSteps.numeral (Prepared.startConfig L n b.roots) _).injective.eq_iff
  letI : DecidableEq (b.arrays R.1).Y := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  letI : DecidableEq (b.arrays R.1).Z := inferInstanceAs (DecidableEq (Fin (SingleRun.Spare.reserved n d) × Prepared.RootSlot L n b.roots))
  intro s t bs U W π E g mem I V seen
  dsimp only
  intro reg pre post i j
  have h := b.path.built
  have hn := h.hn
  have pos := b.suffix_positive R _ (Classical.choice post)
  have start := (joined ..).mp reg
  have stop := (joined π W E).mpr ⟨start.1.group g,start.2⟩
  have hl := b.belongs (batches bs)
    (List.mem_map_of_mem (f := fun t : Ticket => batches t.blocks) mem)
  let active := ok g hl I seen start.1 pos.copies
  have room := b.padded_room R _ reg (Classical.choice pre)
    ((PackedFourier.carry π E V (played g I (Nat.pow_pos (by omega)) (a.each (by omega) h.hm h.hd h.hu hl).1
      (padded_group R _ hl) (Flow.Crop.reader pick))).thenDo (Classical.choice post))
  let run := Arrays.Mover.exportGroup π E V
    (played g I (Nat.pow_pos (by omega)) (a.each (by omega) h.hm h.hd h.hu hl).1
      (padded_group R _ hl) (Flow.Crop.reader pick))
    i j _ room stop pos active
  exact ⟨run.val.widen fan le_rfl,
    run.property.widen (by omega) (by omega) fan le_rfl (height hn (by omega))⟩

end ThinMatmul.BudgetTransfer.Packed
