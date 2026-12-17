import ThinMatmul.PacketRecovery
import ThinMatmul.ScanCircuitTensor

/-!
Specialization of shared packet scans to the d-fold tensor of a specified row
map. Inputs are indexed by words over the column alphabet. Only the words
of length d in that alphabet have to be encoded.
-/

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.ScanCost ThinMatmul.WeightedRows
universe u

variable {I J : Type} {K : Type u} [CommRing K] {d w D : Nat}

abbrev Position (cols : List J) (d : Nat) := { t : List J // t ∈ words cols d }

def positions (cols : List J) (d : Nat) : Schedule (Position cols d) where
  entries := (words cols d).attach
  covers := by intro i; exact List.mem_attach _ _

theorem positions_size (cols : List J) (d : Nat) :
    (positions cols d).size = cols.length ^ d := by
  simp only [positions, Schedule.size, List.length_attach]
  induction d with
  | zero => simp [words]
  | succ d ih =>
    simp [words, List.length_flatMap, List.map_const', List.sum_replicate_nat, ih,
      Nat.pow_succ, Nat.mul_comm]

def extend [DecidableEq J] (cols : List J) (d : Nat)
    (x : Position cols d → K) (t : List J) : K :=
  if h : t ∈ words cols d then x ⟨t, h⟩ else 0

variable [DecidableEq J] (cols : List J) (A : I → J → K)

/-- Restricting to the actual input positions and extending by zero preserves
the requested tensor coordinates. -/
theorem tensor_extend (row : List I) (h : row.length = d) (x : List J → K) :
    tensor cols A row (extend cols d (fun i => x i.val)) = tensor cols A row x := by
  rw [tensor_expansion, tensor_expansion, h]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  simp [extend, ht]

def tensorRun (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) (mark : I → Bool) (a b : Nat)
    (scan : Fin d → (List J → K) → List I → K) (X : Fin w → List J → K) :
    List I → Fin w → K :=
  run (positions cols d) E C (mask mark a b d)
    (fun i x => scan i (extend cols d x)) (fun j t => X j t.val)

/-- This instance only requires the ordinary cyclic scan to evaluate rows
at successful starts. Its target is now the actual tensor formula. -/
theorem tensor_recovery (E : Encoder w d D)
    (C : (Nat → Bool) → Decoder K w d D) (mark : I → Bool)
    {a b : Nat} (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (scan : Fin d → (List J → K) → List I → K)
    (ok : ∀ row : List I, row.length = d → ∀ s : Fin d,
      mask mark a b d row s.val = true → ∀ x, scan s x row = tensor cols A row x)
    (X : Fin w → List J → K) (row : List I)
    (len : row.length = d) (want : cutoff (a*d) b ≤ row.countP mark)
    (j : Fin w) :
    tensorRun cols E C mark a b scan X row j = tensor cols A row (X j) := by
  let target := fun r x => tensor cols A r (extend cols d x)
  have hz : ∀ r, target r (fun _ => 0) = 0 := by
    intro r
    simp [target, tensor_expansion, extend, Semiring.mul_zero, sumOn_zero]
  have ha : ∀ r x y, target r (fun i => x i + y i) = target r x + target r y := by
    intro r x y
    unfold target
    rw [← tensor_add]
    apply congrArg (tensor cols A r)
    funext t
    unfold extend
    split <;> simp [Semiring.add_zero]
  unfold tensorRun
  refine (marked_recovery _ _ _ _ hb code target hz ha _ ?_ _ row len want j).trans ?_
  · intro r h _ s hs x
    exact ok r h s hs _
  · exact tensor_extend cols A row len (X j)

end ThinMatmul.PacketRecovery
