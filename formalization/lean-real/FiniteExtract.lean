import FiniteMasks
import FiniteSeed

/-! Number every schedule concretely and extract a valid finite record. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra IntegralLayers Layer WindowPower ShortListScale
open StoppedList Transpose GroupedCopies GroupedRect.Combine
variable {n d I x y k C m : ℕ}

namespace Number
variable (w : FixedSeed n d I x y k C m)
def e := enum w.seed.layout.orig w.seed.layout.unique
def f := enum w.seed.layout.slots w.seed.layout.distinct
def g := enum w.seed.rightSlots w.seed.right_nd
def h := enum w.seed.outputSlots w.seed.output_nd

open Aspect.Scale (eraseSteps charges)

def extract : Data I x y k m where
  j := w.seed.layout.orig.size
  s := w.seed.layout.slots.size
  u := w.seed.rightSlots.size
  v := w.seed.outputSlots.size
  r := w.seed.r
  P := w.seed.P
  Q := w.seed.Q
  B := w.seed.B
  D := w.seed.D
  exponent := charges w.seed.X + charges w.seed.Y + charges w.seed.Z
  place := tab (f w ∘ w.seed.layout.place ∘ (e w).symm)
  fromSlot := tab fun i => (w.seed.layout.atSlot ((f w).symm i)).map (e w)
  agreement := by
    intro j i
    rw [read_tab,read_tab]
    change Option.map _ _ = some i ↔ f w (w.seed.layout.place ((e w).symm i)) = j
    rw [← Equiv.eq_symm_apply,← w.seed.layout.exact_slot]
    cases w.seed.layout.atSlot ((f w).symm j) <;> simp [← Equiv.eq_symm_apply]
  first := store (m:=m) (f w) (eraseSteps w.seed.X)
  right := store (m:=m) (g w) (eraseSteps w.seed.Y)
  output := store (m:=m) (h w) (eraseSteps w.seed.Z)
  keys := tab (w.seed.key ∘ (e w).symm)
  ys := record (GroupedRect.Combine.blocks I y k) (g w ∘ w.seed.loadY)
  zs := record (GroupedRect.Combine.blocks I x k) (h w ∘ w.seed.loadZ)
  target := tab fun i => (f w (w.seed.ports i).1,g w (w.seed.ports i).2.1,h w (w.seed.ports i).2.2)
  tests := w.bands.map (capture (f w) (eraseSteps w.seed.X).length)

@[simp] theorem erase_eq {M P : ℕ} {U : Type} {p : 0 < M} (l : StepList p U P) :
    eraseSteps l = cleared l := rfl

theorem single (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    PowerDigits.single (extract w).layout (extract w).X (extract w).key
      (extract w).slotCode (extract w).rightCode (extract w).outputCode i j o =
    (tower m).D.embed (((m^(extract w).exponent:ℕ):ℤ)*(Target I x y k).coeff i j o) := by
  refine Eq.trans ?_ (w.seed.single i j o)
  unfold PowerDigits.single
  apply congrArg (GradedExpansion.Plan.sumOn _)
  funext z
  simp only [Data.slotCode,Data.rightCode,Data.outputCode,Data.ports,Data.loadY,Data.loadZ,
    Data.X,Data.Y,Data.Z,extract,erase_eq,read_store,read_tab,get_record,Function.comp_apply,
    Seed.slot,Seed.right,Seed.output]
  congr 1
  · congr 1
    · apply execute
      intro s
      simp only [PowerDigits.start,Data.layout,Data.key,read_tab,Equiv.symm_apply_apply]
      cases w.seed.layout.atSlot s <;> simp
    · apply execute
      intro s
      simp [Transpose.basis,Transpose.put]
  · apply execute
    intro s
    simp [Transpose.basis,Transpose.put]

theorem valid : (extract w).Valid n d C := by
  have cov := grade w.seed.X _ w.seed.covers
  rw [w.sound] at cov
  refine ⟨w.seed.hm,single w,?_,?_,?_,?_,w.seed.growth,w.seed.positive,?_,w.seed.fan,?_,?_,w.seed.size,?_,?_,?_,?_,w.small.scale⟩
  · simp only [Data.X,extract,erase_eq,read_store]
    exact covered (f w) (eraseSteps w.seed.X) w.bands cov
  · intro b hb
    simp only [Data.bands,Data.bs,extract] at hb
    obtain ⟨b0,h0,rfl⟩ := List.mem_map.mp hb
    obtain ⟨b1,h1,rfl⟩ := List.mem_map.mp h0
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h1
    have hc' := w.seed.last (RationalStop.real c) (w.sound.symm ▸ List.mem_map_of_mem hc)
    simpa only [Data.X,extract,erase_eq,read_store,List.length_map,cleared] using! hc'
  · simpa only [Data.layout,extract,Schedule.size_fin] using w.seed.pad
  · simpa only [Data.layout,extract,Schedule.size_fin] using w.seed.fits
  · intro b hb
    simp only [Data.bands,Data.bs,extract] at hb
    obtain ⟨b0,h0,rfl⟩ := List.mem_map.mp hb
    obtain ⟨b1,h1,rfl⟩ := List.mem_map.mp h0
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp h1
    have hc' := w.seed.grades (RationalStop.real c) (w.sound.symm ▸ List.mem_map_of_mem hc)
    have l := law (f w) (eraseSteps w.seed.X).length c _ hc'
    rw [f,enum_entries] at l
    exact l
  · simp only [Data.X,extract,erase_eq,read_store,List.length_map,cleared]; exact w.seed.steps
  · have hw := w.seed.weight
    rw [w.sound] at hw
    simpa only [Data.bands,Data.bs,extract,budget,List.map_map,Function.comp_def] using! hw
  · simp only [Data.Y,Data.Z,Data.rightSlots,Data.outputSlots,extract,erase_eq,read_store,
      List.length_map,cleared,Sparse.vectorCost,Schedule.size_fin]
    exact w.seed.work
  · simp only [Data.X,extract,erase_eq,read_store]
    exact heights (m:=m) (f w) _ w.small.X
  · simp only [Data.Y,extract,erase_eq,read_store]
    exact heights (m:=m) (g w) _ w.small.Y
  · simp only [Data.Z,extract,erase_eq,read_store]
    exact heights (m:=m) (h w) _ w.small.Z

end Number
end ThinMatmul.BudgetTransfer.Flat
