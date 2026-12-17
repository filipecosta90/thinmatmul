import ThinMatmul.WeightedScanReverseCost

/-!
# Weighted shared scans in both directions

Transpose each row decoder into the successful packet symbols,
run sparse reverse scans on those symbols and finish with a single
transposed encoder per input coordinate. No bound on the number
of output ports of the original one-axis network is required.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (matrix coeff tensor_expansion coeff_swap lookup lookup_map
  sumOn sumOn_zero sumOn_filter)
open ThinMatmul.PacketRecovery (Symbol symbols reverseDecode reverse_sum reverse_inverse reverse_dot
  batchCost batch_count shared_bound block block_read batch_lt Adder)
open ThinMatmul.ScanCost (cutoff)
open ThinMatmul.Transpose (Network)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A] {K : Type u} [CommRing K]
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable {γ R : A} {d B L : Nat} (N : Network K J I) (rate : I → A) (c : Code K γ R d)

section Execution
variable [DecidableEq I] [DecidableEq J]

def injectRow (Y : Fin c.w → List I → K) (row : List I) : Symbol d c.D → K :=
  if (d:A)*γ ≤ value rate row then
    let good := mask rate row
    reverseDecode (c.C good) good (fun i => Y i row)
  else fun _ => 0

def reverseBatch (Y : Fin c.w → List I → K) : List J → Fin c.w → K :=
  let packets := (symbols d c.D).entries.map fun s =>
    (s, backStart N rate d (fun r => injectRow rate c Y r s) s.1.val)
  fun t => c.E.reverse (symbols d c.D).entries
    (fun s => Schedule.lookup s (packets.map (fun e => (e.1, e.2 t))))

theorem reverseBatch_correct (hR : 0 < R) (cap : ∀ i, rate i ≤ R)
    (Y : Fin c.w → List I → K) (t : List J) (ht : t ∈ words N.inputs.entries d) (j : Fin c.w) :
    reverseBatch N rate c Y t j =
      sumOn (requested rate N.outputs.entries γ d)
        (fun row => coeff (matrix N) row t * Y j row) := by
  have h (s : Symbol d c.D) :
      backStart N rate d (fun r => injectRow rate c Y r s) s.1.val t =
      sumOn (words N.outputs.entries d)
        (fun row => coeff (matrix N) row t * injectRow rate c Y row s) := by
    rw [backStart_correct N rate d _ s.1.isLt _ _ ht, tensor_expansion,
      ((mem_words _ _ _).mp ht).1]
    · simp only [coeff_swap]
    · intro row _ fail
      unfold injectRow
      split
      · simp [reverseDecode, fail]
      · rfl
  unfold reverseBatch
  simp only [List.map_map, Function.comp_def, Schedule.lookup_map, h]
  rw [reverse_sum c.E _ (fun row => coeff (matrix N) row t) (injectRow rate c Y),
    requested, ← sumOn_filter]
  unfold sumOn
  apply congrArg List.sum
  apply List.map_congr_left
  intro row hm
  by_cases want : (d:A)*γ ≤ value rate row
  · have inv := c.row_inverse rate hR cap row ((mem_words _ _ _).mp hm).1 want
    simp only [injectRow, want, ite_true, reverse_inverse c.E _ _ inv, decide_true,
      Semiring.mul_one]
  · simp only [injectRow, want, ite_false, decide_false, Bool.false_eq_true, reverse_dot,
      Semiring.mul_zero, sumOn_zero]

def reverseAll (Y : Fin B → List I → K) : Fin B → List J → K :=
  let batches := (List.range (cutoff B c.w)).map fun k =>
    let batch := reverseBatch N rate c (block Y k)
    (k, (words N.inputs.entries d).map fun t => (t, batch t))
  fun i t =>
    let j : Fin c.w := ⟨i.val % c.w, Nat.mod_lt _ c.pos⟩
    lookup t (fun _ => 0) (lookup (i.val / c.w) [] batches) j

theorem reverseAll_correct (hR : 0 < R) (cap : ∀ i, rate i ≤ R)
    (Y : Fin B → List I → K) (i : Fin B)
    (t : List J) (ht : t ∈ words N.inputs.entries d) :
    reverseAll N rate c Y i t =
      sumOn (requested rate N.outputs.entries γ d)
        (fun row => coeff (matrix N) row t * Y i row) := by
  unfold reverseAll
  dsimp only
  rw [lookup_map _ (fun k => (words N.inputs.entries d).map fun t =>
      (t, reverseBatch N rate c (block Y k) t)) _
      (List.mem_range.mpr (batch_lt c.pos i))]
  rw [lookup_map _ (reverseBatch N rate c (block Y (i.val / c.w))) _ ht]
  rw [reverseBatch_correct N rate c hR cap _ _ ht, block_read c.pos]

end Execution

def reverseAllCost (B : Nat) :=
  cutoff B c.w * (N.inputs.size ^ d * c.E.reverseCost (symbols d c.D).entries +
    (symbols d c.D).size * backCostStart N rate d +
    (requested rate N.outputs.entries γ d).length * c.w * (symbols d c.D).size * 2)

variable (E : Exponential A)

theorem reverse_budget (pos : 0 < γ) (hm : mass rate E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) (many : d ≤ B) :
    reverseAllCost N rate c B ≤ 401 * (16*B) * c.D * N.inputs.size^d * L := by
  have step : backCostStart N rate d ≤ 2 * (N.inputs.size^d * (2*L)) :=
    Nat.le_trans (backCostStart_le N rate d E hm L hL hc) (Nat.le_of_eq (by grind))
  have few' : (requested rate N.outputs.entries γ d).length * 2^d ≤ N.inputs.size^d := by
    apply few rate E _ hm
    intro x _ h
    exact Std.le_trans (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (Std.le_of_lt pos))
      (of_decide_eq_true h)
  have base := shared_bound c.E _ _ _ (2*L) 96 B c.packet (by omega) c.pos c.fit c.small
    many c.cost step few'
  have extra : cutoff B c.w * (N.inputs.size^d * (symbols d c.D).size) ≤
      (16*B) * c.D * N.inputs.size^d * L := by
    rw [symbols, Schedule.size_pair, Schedule.size_fin, Schedule.size_fin]
    calc
      _ = (cutoff B c.w * d) * c.D * N.inputs.size^d := by
        simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
      _ ≤ (16*B) * c.D * N.inputs.size^d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (batch_count c.pos c.fit c.small many))
      _ ≤ _ := Nat.le_mul_of_pos_right _ hL
  unfold reverseAllCost
  rw [Adder.reverse_cost]
  unfold batchCost at base
  change cutoff B c.w * (N.inputs.size ^ d * ((symbols d c.D).size + 2 * c.E.cost) + _ + _) ≤ _
  grind

theorem reverse_cost_le (pos : 0 < γ) (hm : mass rate E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) (many : d ≤ B) :
    (reverseAllCost N rate c B : A) * γ ≤ ((401*16*2305*B*N.inputs.size^d*L : Nat) : A) * R := by
  let T := 401*16*B*N.inputs.size^d*L
  have h : reverseAllCost N rate c B ≤ T*c.D :=
    Nat.le_trans (reverse_budget N rate c E pos hm hL hc many) (Nat.le_of_eq (by unfold T; grind))
  have up := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R := A) _ _ h) (Std.le_of_lt pos)
  rw [Semiring.natCast_mul, Semiring.mul_assoc] at up
  have last := OrderedRing.mul_le_mul_of_nonneg_left c.size
    (OrderedRing.natCast_nonneg (R := A) (a := T))
  rw [show 401*16*2305*B*N.inputs.size^d*L = T*2305 by unfold T; grind,
    Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2305, Semiring.mul_assoc]
  exact Std.le_trans up last

/-- The selected tensor rows and their transpose, using one code in
both directions. Neither operation enumerates the discarded rows as
arithmetic gates. -/
theorem shared_both [DecidableEq I] [DecidableEq J]
    (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ i, rate i ≤ R)
    (hm : mass rate E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hd : 0 < d) (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) :
    ((requested rate N.outputs.entries γ d).length : A) * E.e ((d:A)*γ) ≤
      mass rate E N.outputs.entries ^ d ∧
    ∃ c : Code K γ R d, ∀ B ≥ d,
      (allCost N rate c B : A)*γ ≤ ((100*16*2305*B*N.inputs.size^d*L : Nat) : A)*R ∧
      (reverseAllCost N rate c B : A)*γ ≤ ((401*16*2305*B*N.inputs.size^d*L : Nat) : A)*R ∧
      (∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
        (d:A)*γ ≤ value rate row → allBatches N rate c X i row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t)) ∧
      (∀ (Y : Fin B → List I → K) (i : Fin B) (t : List J), t ∈ words N.inputs.entries d →
        reverseAll N rate c Y i t = sumOn (requested rate N.outputs.entries γ d)
          (fun row => coeff (matrix N) row t * Y i row)) := by
  obtain ⟨size,code,forward⟩ := shared_scans N rate E pos hγ cap hm hd hL hc
  exact ⟨size,code,fun B many => ⟨(forward B many).1, reverse_cost_le N rate code E pos hm hL hc many,
    (forward B many).2, reverseAll_correct N rate code (Std.lt_of_lt_of_le pos hγ) cap⟩⟩

end ThinMatmul.WeightedScan
