import ThinMatmul.GroupedRectBank
import ThinMatmul.GroupedVectorPorts

/-! Deleting a zero term restricts the output ports of the right map
and removes the corresponding input from the decoder's scatter. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind Transpose ScanCircuit MultiTensor GroupedRect
universe w
variable {K : Type w} [CommRing K] {Q O : Type} (keep : Q → Bool)

abbrev Live := {q : Q // keep q}

def retained (s : Schedule Q) : Schedule (Live keep) where
  entries := (s.entries.filter keep).attachWith _ (fun _ h => (List.mem_filter.mp h).2)
  covers q := (List.mem_attachWith _ _).mpr (List.mem_filter.mpr ⟨s.covers _,q.property⟩)

theorem mapped (s : Schedule Q) :
    (retained keep s).entries.map Subtype.val = s.entries.filter keep := by
  simp [retained]

theorem count (s : Schedule Q) : (retained keep s).size ≤ s.size := by
  simp only [Schedule.size,retained,List.length_attachWith]
  exact List.length_filter_le ..

theorem nodup (s : Schedule Q) (nd : s.entries.Nodup) :
    (retained keep s).entries.Nodup := by
  have h : ((retained keep s).entries.map Subtype.val).Nodup := by
    rw [mapped]
    exact List.Nodup.sublist List.filter_sublist nd
  exact List.Pairwise.of_map _ (fun _ _ ne e => ne (congrArg Subtype.val e)) h

theorem restrict_sum (s : Schedule Q) (f : Q → K) (g : Live keep → K)
    (same : ∀ q, g q = f q.val) (dead : ∀ q, keep q = false → f q = 0) :
    sumOn (retained keep s).entries g = sumOn s.entries f := by
  rw [show g = (fun q => f q.val) from funext same,← PowerFormula.sum_map,mapped]
  refine Eq.trans (Panel.total_filter _ _ _) ?_
  apply congr_sum
  intro q _
  cases h : keep q <;> simp [dead,h]

def pad (v : Live keep → K) (q : Q) := if h : keep q then v ⟨q,h⟩ else 0

def decoder (C : Network K Q O) : Network K (Live keep) O :=
  { C with
    inputs := retained keep C.inputs
    inDistinct := nodup keep _ C.inDistinct
    input := C.input ∘ Subtype.val }

omit [CommRing K] in
theorem decoder_cost (C : Network K Q O) : (decoder keep C).cost ≤ C.cost :=
  Nat.add_le_add_right (count keep C.inputs) _

theorem decoder_eval (C : Network K Q O) (v : Live keep → K) :
    (decoder keep C).eval v = C.eval (pad keep v) := by
  letI := C.eqReg
  have eq : scatter (C.input ∘ Subtype.val) v (retained keep C.inputs).entries =
      scatter C.input (pad keep v) C.inputs.entries := by
    funext j
    rw [scatter_at C.regs C.distinct,scatter_at C.regs C.distinct]
    apply restrict_sum
    · intro q
      simp [pad,q.property]
    · intro q h
      simp [pad,h,Semiring.zero_mul]
  simp only [Network.eval,decoder]
  erw [eq]
  rfl

end ThinMatmul.ShortGrid
