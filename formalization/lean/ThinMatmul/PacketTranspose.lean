import ThinMatmul.ScanCircuitReverse
import ThinMatmul.PacketScans
import ThinMatmul.PacketRecovery
import ThinMatmul.Transpose
import ThinMatmul.ScanCircuitTensor

/-!
Reversal of the packet encoder and the row-dependent decoder. Reverse
the shared table of wires exactly once, even when the output ports repeat.
-/

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.Transpose ThinMatmul.ScanCircuit
universe u
variable {K : Type u} [CommRing K] {I J O : Type}

namespace Adder

def extend (s : Schedule J) : Schedule (Option J) where
  entries := none :: s.entries.map some
  covers
    | none => by simp
    | some j => by simp [s.covers j]

theorem extend_distinct (s : Schedule J) (h : s.entries.Nodup) :
    (extend s).entries.Nodup := by
  simp only [extend, List.nodup_cons]
  exact ⟨by simp, List.Pairwise.map some (fun _ _ h e => h (Option.some.inj e)) h⟩

theorem extend_pairing (s : Schedule J) (x : J → K) (z : K) (v : Option J → K) :
    pairing (extend s).entries v (push x z) =
      v none * z + pairing s.entries (fun j => v (some j)) x := by
  simp [extend, pairing, push, Function.comp_def]

/-- Scatter each output value once, including the unused zero port.
After reversing the rest of a circuit, add the value of the fresh wire
to each predecessor and drop the fresh wire. This also handles i = j. -/
def reverse (ports : List O) (y : O → K) :
    {J : Type} → [DecidableEq J] → Adder O J → J → K
  | _, _, .finish out =>
      let v := scatter out y ports
      fun j => v (some j)
  | _, _, .step i j next =>
      let v := reverse ports y next
      let u := put (fun k => v (some k)) i (v (some i) + v none)
      put u j (u j + v none)

def reverseCost (ports : List O) : {J : Type} → Adder O J → Nat
  | _, .finish _ => ports.length
  | _, .step _ _ next => reverseCost ports next + 2

theorem reverse_cost (ports : List O) (c : Adder O J) :
    c.reverseCost ports = ports.length + 2 * c.cost := by
  induction c with
  | finish => simp [reverseCost, cost]
  | step _ _ _ ih => rw [reverseCost, ih, cost]; omega

theorem reverse_pairing (s : Schedule J) (hs : s.entries.Nodup)
    (ports : List O) (c : Adder O J) (x : J → K) (y : O → K) : ∀ [DecidableEq J],
    pairing s.entries (c.reverse ports y) x = pairing ports y (c.eval x) := by
  induction c with
  | finish out =>
    intro inst
    have h := scatter_pairing (extend s) (extend_distinct s hs) out ports y (push x 0)
    rw [extend_pairing] at h
    simp only [Semiring.mul_zero, AddCommMonoid.zero_add] at h
    exact h
  | step i j next ih =>
    intro inst
    have h := @ih (extend s) (extend_distinct s hs) (push x (x i + x j)) inferInstance
    rw [extend_pairing] at h
    rw [eval, ← h]
    simp only [reverse, pairing_put s hs]
    grind

end Adder

end ThinMatmul.PacketRecovery

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.Transpose ThinMatmul.ScanCircuit
universe u
variable {K : Type u} [CommRing K] {I J : Type} {w d D : Nat}

theorem packet_swap (f : I → J → K) (l : List I) (m : List J) :
    sumOn l (fun i => sumOn m (f i)) = sumOn m (fun j => sumOn l (fun i => f i j)) := by
  induction l with
  | nil => simp [sumOn_zero]
  | cons i l ih => simp only [sumOn_cons, sumOn_add, ih]

def reverseDecode (C : Decoder K w d D) (good : Nat → Bool) (y : Fin w → K)
    (s : Symbol d D) : K :=
  if good s.1.val then sumOn (List.finRange w) (fun j => C j s * y j) else 0

theorem reverseDecode_pairing (C : Decoder K w d D) (good : Nat → Bool)
    (x : Symbol d D → K) (y : Fin w → K) :
    pairing (symbols d D).entries (reverseDecode C good y) x =
      pairing (List.finRange w) y (decode C good x) := by
  let f := fun (j : Fin w) (s : Symbol d D) =>
    y j * (if good s.1.val then C j s * x s else 0)
  have h := packet_swap f (List.finRange w) (symbols d D).entries
  have lhs : pairing (List.finRange w) y (decode C good x) =
      sumOn (List.finRange w) (fun j => sumOn (symbols d D).entries (f j)) := by
    unfold f
    simp only [sumOn_mul]
    rfl
  rw [lhs, h]
  change sumOn _ _ = _
  apply congrArg (sumOn _)
  funext s
  unfold reverseDecode f
  split
  · rw [show ∀ z : K, z * x s = x s * z by intro; grind, ← sumOn_mul]
    apply congrArg (sumOn _)
    funext j
    grind
  · simp [Semiring.mul_zero, Semiring.zero_mul, sumOn_zero]

theorem reverse_inverse (E : Encoder w d D) (C : Decoder K w d D) (good : Nat → Bool)
    (inv : LeftInverse E C good) (y : Fin w → K) :
    E.reverse (symbols d D).entries (reverseDecode C good y) = y := by
  funext j
  have h := E.reverse_pairing (Schedule.fin w) (List.nodup_finRange w)
    (symbols d D).entries (basis j) (reverseDecode C good y)
  rw [reverseDecode_pairing] at h
  rw [show decode C good (E.eval (basis j)) = basis j from funext (inv _)] at h
  rw [pairing_swap, pairing_basis _ (List.nodup_finRange w), pairing_swap] at h
  exact h.trans (pairing_basis (Schedule.fin w) (List.nodup_finRange w) j y)

end ThinMatmul.PacketRecovery

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.Transpose ThinMatmul.ScanCircuit
open ThinMatmul.WeightedRows ThinMatmul.ScanCost
universe u
variable {K : Type u} [CommRing K] {I J : Type} {w d D : Nat}

theorem reverse_dot (E : Encoder w d D) (y : Symbol d D → K) (i : Fin w) :
    E.reverse (symbols d D).entries y i =
    sumOn (symbols d D).entries (fun s => E.eval (basis i) s * y s) := by
  have h := E.reverse_pairing (Schedule.fin w) (List.nodup_finRange w)
    (symbols d D).entries (basis i) y
  rw [pairing_swap, pairing_basis _ (List.nodup_finRange w), pairing_swap] at h
  exact h

theorem reverse_sum (E : Encoder w d D) (l : List I)
    (c : I → K) (u : I → Symbol d D → K) (j : Fin w) :
    E.reverse (symbols d D).entries
      (fun s => sumOn l (fun i => c i * u i s)) j =
      sumOn l (fun i => c i * E.reverse (symbols d D).entries (u i) j) := by
  simp only [reverse_dot, ← sumOn_mul]
  rw [packet_swap]
  apply congrArg (sumOn l)
  funext i
  apply congrArg (sumOn _)
  funext s
  grind

variable [DecidableEq I] [DecidableEq J]
    (N : Network K J I) (mark : I → Bool) (a b : Nat)
    (E : Encoder w d D) (C : (Nat → Bool) → Decoder K w d D)

def injectRow (Y : Fin w → List I → K) (row : List I) : Symbol d D → K :=
  if cutoff (a*d) b ≤ row.countP mark then
    let good := mask mark a b d row
    reverseDecode (C good) good (fun i => Y i row)
  else fun _ => 0

def reverseBatch (Y : Fin w → List I → K) : List J → Fin w → K :=
  let packets := (symbols d D).entries.map fun s =>
    (s, backStart N mark a b d (fun r => injectRow mark a b C Y r s) s.1.val)
  fun t => E.reverse (symbols d D).entries
    (fun s => Schedule.lookup s (packets.map (fun e => (e.1, e.2 t))))

theorem reverseBatch_correct (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (Y : Fin w → List I → K) (t : List J) (ht : t ∈ words N.inputs.entries d) (j : Fin w) :
    reverseBatch N mark a b E C Y t j =
      sumOn (requested N.outputs.entries mark a b d)
        (fun row => coeff (matrix N) row t * Y j row) := by
  have h (s : Symbol d D) :
      backStart N mark a b d (fun r => injectRow mark a b C Y r s) s.1.val t =
      sumOn (words N.outputs.entries d)
        (fun row => coeff (matrix N) row t * injectRow mark a b C Y row s) := by
    rw [backStart_correct N mark a b d _ s.1.isLt _ _ ht, tensor_expansion,
      ((mem_words _ _ _).mp ht).1]
    · simp only [coeff_swap]
    · intro row _ fail
      have fail' : ¬mask mark a b d row s.1.val := fail
      unfold injectRow
      split
      · simp [reverseDecode, fail']
      · rfl
  unfold reverseBatch
  simp only [List.map_map, Function.comp_def, Schedule.lookup_map, h]
  rw [reverse_sum E _ (fun row => coeff (matrix N) row t) (injectRow mark a b C Y),
    requested, ← sumOn_filter]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro row hm
  by_cases want : cutoff (a*d) b ≤ row.countP mark
  · have inv := marked_inverse mark E C hb code row ((mem_words _ _ _).mp hm).1 want
    simp only [injectRow, want, ite_true, reverse_inverse E _ _ inv, decide_true,
      Semiring.mul_one]
  · simp only [injectRow, want, ite_false, decide_false, Bool.false_eq_true, reverse_dot, Semiring.mul_zero,
      sumOn_zero]

end ThinMatmul.PacketRecovery

namespace ThinMatmul.PacketRecovery
open Lean.Grind ThinMatmul.Transpose ThinMatmul.ScanCircuit
open ThinMatmul.WeightedRows ThinMatmul.ScanCost
universe u
variable {K : Type u} [CommRing K] {I J : Type} {w d D B : Nat}
variable [DecidableEq I] [DecidableEq J]
    (N : Network K J I) (mark : I → Bool) (a b : Nat)
    (E : Encoder w d D) (C : (Nat → Bool) → Decoder K w d D)

/-- Perform one reverse encode per input position, returning all w results
    for that position together. Divide the row weights into blocks of w
    arrays and zero-pad just the final block. -/
def reverseAll (hw : 0 < w) (Y : Fin B → List I → K) : Fin B → List J → K :=
  let batches := (List.range (cutoff B w)).map fun k =>
    let batch := reverseBatch N mark a b E C (block Y k)
    (k, (words N.inputs.entries d).map fun t => (t, batch t))
  fun i t =>
    let j : Fin w := ⟨i.val % w, Nat.mod_lt _ hw⟩
    lookup t (fun _ => 0) (lookup (i.val / w) [] batches) j

theorem reverseAll_correct (hb : 0 < b) (code : Threshold E C (cutoff (a*d) (2*b)))
    (hw : 0 < w) (Y : Fin B → List I → K) (i : Fin B)
    (t : List J) (ht : t ∈ words N.inputs.entries d) :
    reverseAll N mark a b E C hw Y i t =
      sumOn (requested N.outputs.entries mark a b d)
        (fun row => coeff (matrix N) row t * Y i row) := by
  unfold reverseAll
  dsimp only
  rw [lookup_map _ (fun k => (words N.inputs.entries d).map fun t =>
      (t, reverseBatch N mark a b E C (block Y k) t)) _
      (List.mem_range.mpr (batch_lt hw i))]
  rw [lookup_map _ (reverseBatch N mark a b E C (block Y (i.val / w))) _ ht]
  rw [reverseBatch_correct N mark a b E C hb code _ _ ht, block_read hw]

def reverseAllCost (B : Nat) :=
  cutoff B w * (N.inputs.size ^ d * E.reverseCost (symbols d D).entries +
    (symbols d D).size * backCostStart N mark a b d +
    (requested N.outputs.entries mark a b d).length * w * (symbols d D).size * 2)

omit [CommRing K] [DecidableEq I] [DecidableEq J] in
theorem reverseAllCost_le (L c B : Nat) (hL : 0 < L) (hc : N.cost ≤ N.inputs.size * L)
    (ha : 0 < a) (hb : 0 < b)
    (hm : N.outputs.entries.countP (fun x => !mark x) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hp : 0 < D) (hw : 0 < w) (ratio : d ≤ 8*w) (small : w ≤ d)
    (many : d ≤ B) (he : E.cost ≤ c * d) :
    reverseAllCost N mark a b E B ≤ (4*(c+4)+1) * (16*B) * D * N.inputs.size^d * L := by
  have base := marked_cost N.outputs.entries mark ha hb hm rfl gap E (2*L) c B
    hp (by omega) hw ratio small many he
  have step : backCostStart N mark a b d ≤
      work (retained N.outputs.entries mark a b) N.inputs.size (2*L) d :=
    layer_cost_le N mark a b d _ _ (transpose_budget N mark a b L hL hc ha hm gap)
  have extra : cutoff B w * (N.inputs.size^d * (symbols d D).size) ≤
      (16*B) * D * N.inputs.size^d * L := by
    rw [symbols, Schedule.size_pair, Schedule.size_fin, Schedule.size_fin]
    calc
      _ = (cutoff B w * d) * D * N.inputs.size^d := by
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (16*B) * D * N.inputs.size^d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (batch_count hw ratio small many))
      _ ≤ _ := Nat.le_mul_of_pos_right _ hL
  generalize hm' : work (retained N.outputs.entries mark a b) N.inputs.size (2*L) d = m at *
  unfold reverseAllCost
  rw [Adder.reverse_cost, requested_size]
  have mul := Nat.mul_le_mul_left (cutoff B w) (Nat.mul_le_mul_left (symbols d D).size step)
  unfold batchCost at base
  change cutoff B w * (N.inputs.size ^ d * ((symbols d D).size + 2 * E.cost) + _ + _) ≤ _
  grind

end ThinMatmul.PacketRecovery
