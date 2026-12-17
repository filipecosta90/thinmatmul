import ThinMatmul.PacketTensor
import ThinMatmul.ScanCircuit

/-! Shared scans with a concrete one-axis network. Output rows use the
actual cyclic scan selected by the symbol index. The final batch is padded
with zero arrays and only the requested rows are scheduled for decoding.
The encoder size and the threshold left inverse are parameters of the
reduction to Lemma A.2. -/

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.ScanCost ThinMatmul.WeightedRows
open ThinMatmul.Transpose (Network)
universe u
variable {I J : Type} {K : Type u} [CommRing K] {d w D B : Nat}

def requested (rows : List I) (mark : I → Bool) (a b d : Nat) :=
  (words rows d).filter fun row => decide (cutoff (a*d) b ≤ row.countP mark)

theorem requested_size (rows : List I) (mark : I → Bool) (a b d : Nat) :
    (requested rows mark a b d).length = count rows mark a b d := by
  simp [requested, count, List.countP_eq_length_filter]

def block (X : Fin B → List J → K) (batch : Nat) (i : Fin w) (t : List J) : K :=
  if h : batch*w + i.val < B then X ⟨_, h⟩ t else 0

theorem block_read (hw : 0 < w) (X : Fin B → List J → K) (i : Fin B) :
    block X (i.val / w) (⟨i.val % w, Nat.mod_lt _ hw⟩ : Fin w) = X i := by
  funext t
  have eq : i.val / w * w + i.val % w = i.val := Nat.div_add_mod' _ _
  simp only [block, eq, i.isLt, dite_true]

theorem batch_lt (hw : 0 < w) (i : Fin B) : i.val / w < cutoff B w := by
  apply (Nat.div_lt_iff_lt_mul hw).mpr
  exact Nat.lt_of_lt_of_le i.isLt ((cutoff_le_iff hw).mp (Nat.le_refl _))

variable [DecidableEq I] [DecidableEq J]
    (N : Network K J I) (mark : I → Bool) (a b : Nat)
    (E : Encoder w d D) (C : (Nat → Bool) → Decoder K w d D)

/-- All individual scans in a batch, shared across its requested rows. -/
def oneBatch (X : Fin w → List J → K) : List I → Fin w → K :=
  tensorRun N.inputs.entries E C mark a b
    (fun i x => runStart N mark a b d x i.val) X

/-- Each list entry stores a result of one dense decoding. -/
def batchTable (X : Fin w → List J → K) : List (List I × List (Fin w × K)) :=
  let vals := oneBatch N mark a b E C X
  (requested N.outputs.entries mark a b d).map fun row =>
    (row, (List.finRange w).map (fun j => (j, vals row j)))

def allBatches (hw : 0 < w) (X : Fin B → List J → K) : Fin B → List I → K :=
  let tables := (List.range (cutoff B w)).map fun k =>
    (k, batchTable N mark a b E C (block X k))
  fun i row =>
    let j : Fin w := ⟨i.val % w, Nat.mod_lt _ hw⟩
    lookup j 0 (lookup row [] (lookup (i.val / w) [] tables))

theorem batches_read (hw : 0 < w) (X : Fin B → List J → K) (i : Fin B)
    (row : List I) (hr : row ∈ requested N.outputs.entries mark a b d) :
    allBatches N mark a b E C hw X i row =
    oneBatch N mark a b E C (block X (i.val / w)) row ⟨i.val % w, Nat.mod_lt _ hw⟩ := by
  unfold allBatches
  rw [lookup_map _ (fun k => batchTable N mark a b E C (block X k)) _
    (List.mem_range.mpr (batch_lt hw i))]
  unfold batchTable
  dsimp only
  rw [lookup_map _ (fun r => (List.finRange w).map (fun j =>
      (j, oneBatch N mark a b E C (block X (i.val / w)) r j))) _ hr]
  exact lookup_map _ _ _ (List.mem_finRange _)

variable (A : I → J → K)
    (hN : ∀ (x : J → K) (i : I), N.eval x i = ScanCircuit.dot N.inputs.entries A i x)
include hN

theorem oneBatch_correct (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (X : Fin w → List J → K) (row : List I)
    (len : row.length = d) (want : cutoff (a*d) b ≤ row.countP mark) (j : Fin w) :
    oneBatch N mark a b E C X row j = tensor N.inputs.entries A row (X j) := by
  apply tensor_recovery _ _ _ _ _ hb code _ _ X row len want j
  intro r hr s hs x
  have hm : r ∈ words N.outputs.entries d :=
    (mem_words _ _ _).mpr ⟨hr, fun i _ => N.outputs.covers i⟩
  exact runStart_correct N mark a b d A hN x r hm s.isLt hs

theorem allBatches_correct (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (hw : 0 < w) (X : Fin B → List J → K) (i : Fin B) (row : List I)
    (len : row.length = d) (want : cutoff (a*d) b ≤ row.countP mark) :
    allBatches N mark a b E C hw X i row = tensor N.inputs.entries A row (X i) := by
  have hr : row ∈ requested N.outputs.entries mark a b d :=
    List.mem_filter.mpr ⟨(mem_words _ _ _).mpr ⟨len, fun i _ => N.outputs.covers i⟩,
      decide_eq_true want⟩
  rw [batches_read _ _ _ _ _ _ hw X i row hr,
    oneBatch_correct _ _ _ _ _ _ A hN hb code _ row len want, block_read hw]

section
omit hN [CommRing K] [DecidableEq I] [DecidableEq J]
/-- Charge generation of the encoder wires, the network gates of the
individual starts and two scalar operations per dense decoding summand.
Table traversal and wire selection are free. -/
def allCost {w d D : Nat} (E : Encoder w d D) (B : Nat) : Nat :=
  cutoff B w * batchCost E (positions N.inputs.entries d).size
    (requested N.outputs.entries mark a b d).length (costStart N mark a b d)

/-- The cost here uses the actual network invocations of the forward scan.
All summands of the dense decoder are charged, including erased packets. -/
theorem allCost_le (L c B : Nat) (hL : 0 < L) (hNcost : N.cost ≤ N.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : N.outputs.entries.countP (fun x => !mark x) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hp : 0 < D) (hw : 0 < w) (ratio : d ≤ 8*w) (small : w ≤ d)
    (many : d ≤ B) (he : E.cost ≤ c * d) :
    allCost N mark a b E B ≤ (c+4) * (16*B) * D * N.inputs.size^d * L := by
  unfold allCost
  rw [positions_size, requested_size]
  apply Nat.le_trans _ (marked_cost N.outputs.entries mark ha hb hm rfl gap E L c B
    hp hL hw ratio small many he)
  apply Nat.mul_le_mul_left
  unfold batchCost
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
    (Nat.mul_le_mul_left _ (costStart_le N mark a b d L hNcost))) (Nat.le_refl _)

end
/-- Shared forward scans, conditional on a packet code with its specified
size and erasure guarantee. The only semantic hypothesis on the network
is the one-axis identity hN. One batch encoder and one masked decoder
family work for every word, every array and every input. -/
theorem shared_forward (L c B : Nat) (hL : 0 < L) (hNcost : N.cost ≤ N.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : N.outputs.entries.countP (fun x => !mark x) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hp : 0 < D) (hw : 0 < w) (ratio : d ≤ 8*w) (small : w ≤ d)
    (many : d ≤ B) (he : E.cost ≤ c * d) (code : Threshold E C (cutoff (a*d) (2*b))) :
    allCost N mark a b E B ≤ (c+4) * (16*B) * D * N.inputs.size^d * L ∧
      ∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
      cutoff (a*d) b ≤ row.countP mark →
      allBatches N mark a b E C hw X i row =
        sumOn (words N.inputs.entries d) (fun t => coeff A row t * X i t) := by
  refine ⟨allCost_le N mark a b E L c B hL hNcost ha hb hm gap hp hw ratio small many he, ?_⟩
  intro X i row len want
  rw [allBatches_correct N mark a b E C A hN hb code hw X i row len want, tensor_expansion, len]

end ThinMatmul.PacketRecovery
