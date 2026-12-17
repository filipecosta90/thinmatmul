import ThinMatmul.WeightedScanCircuit

/-!
# Shared weighted scans, Lemma A.1

One encoder works for every row and every batch of arrays. The start of
each scan is specified by a packet index. The row-specific decoder uses
only successful starts for that row. Work is charged for the encoder,
all scan networks and even a dense decoder for every requested row.
All bounds are stated without division.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (matrix coeff tensor tensor_expansion tensor_add lookup lookup_map
  sumOn sumOn_zero)
open ThinMatmul.PacketRecovery (positions extend run_eq recover_eq tensor_extend
  batchCost shared_bound block block_read positions_size batch_lt)
open ThinMatmul.ScanCost (cutoff)
open ThinMatmul.Transpose (Network)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A] {K : Type u} [CommRing K]
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable {γ R : A} {d B L : Nat} (N : Network K J I) (s : I → A) (c : Code K γ R d)

section Execution
variable [DecidableEq I] [DecidableEq J]

def oneBatch (X : Fin c.w → List J → K) : List I → Fin c.w → K :=
  PacketRecovery.run (positions N.inputs.entries d) c.E c.C (mask s)
    (fun i x => runStart N s d (extend N.inputs.entries d x) i.val)
    (fun j t => X j t.val)

theorem oneBatch_correct (hR : 0 < R) (cap : ∀ i, s i ≤ R)
    (X : Fin c.w → List J → K) (row : List I)
    (len : row.length = d) (want : (d:A)*γ ≤ value s row) (j : Fin c.w) :
    oneBatch N s c X row j = tensor N.inputs.entries (matrix N) row (X j) := by
  let cols := N.inputs.entries
  let target := fun x => tensor cols (matrix N) row (extend cols d x)
  have hz : target (fun _ => 0) = 0 := by
    simp [target, tensor_expansion, extend, Semiring.mul_zero, sumOn_zero]
  have ha : ∀ x y, target (fun i => x i + y i) = target x + target y := by
    intro x y
    unfold target
    rw [← tensor_add]
    apply congrArg (tensor cols (matrix N) row)
    funext t
    unfold extend
    split <;> simp [Semiring.add_zero]
  rw [oneBatch, run_eq]
  refine (recover_eq _ _ _ (c.row_inverse s hR cap row len want) target hz ha _ ?_ _ j).trans ?_
  · intro i hi x
    have mem : row ∈ words N.outputs.entries d :=
      (mem_words _ _ _).mpr ⟨len, fun k _ => N.outputs.covers k⟩
    exact runStart_correct N s d _ row mem i.isLt hi
  · exact tensor_extend cols (matrix N) row len (X j)

def batchTable (X : Fin c.w → List J → K) : List (List I × List (Fin c.w × K)) :=
  let vals := oneBatch N s c X
  (requested s N.outputs.entries γ d).map fun row =>
    (row, (List.finRange c.w).map fun j => (j, vals row j))

def allBatches (X : Fin B → List J → K) : Fin B → List I → K :=
  let tables := (List.range (cutoff B c.w)).map fun k =>
    (k, batchTable N s c (block X k))
  fun i row =>
    let j : Fin c.w := ⟨i.val % c.w, Nat.mod_lt _ c.pos⟩
    lookup j 0 (lookup row [] (lookup (i.val / c.w) [] tables))

theorem allBatches_correct (hR : 0 < R) (cap : ∀ i, s i ≤ R)
    (X : Fin B → List J → K) (i : Fin B) (row : List I)
    (len : row.length = d) (want : (d:A)*γ ≤ value s row) :
    allBatches N s c X i row =
      sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t) := by
  have hr : row ∈ requested s N.outputs.entries γ d :=
    List.mem_filter.mpr ⟨(mem_words _ _ _).mpr ⟨len, fun k _ => N.outputs.covers k⟩,
      decide_eq_true want⟩
  unfold allBatches
  rw [lookup_map _ (fun k => batchTable N s c (block X k)) _
    (List.mem_range.mpr (batch_lt c.pos i))]
  unfold batchTable
  dsimp only
  rw [lookup_map _ (fun r => (List.finRange c.w).map (fun j =>
      (j, oneBatch N s c (block X (i.val / c.w)) r j))) _ hr,
    lookup_map _ (fun j => oneBatch N s c (block X (i.val / c.w)) row j) _ (List.mem_finRange _),
    oneBatch_correct _ _ _ hR cap _ row len want, block_read c.pos, tensor_expansion, len]

end Execution

def allCost (B : Nat) : Nat :=
  cutoff B c.w * batchCost c.E (positions N.inputs.entries d).size
    (requested s N.outputs.entries γ d).length (costStart N s d)

variable (E : Exponential A)

theorem budget (pos : 0 < γ) (hm : mass s E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) (many : d ≤ B) :
    allCost N s c B ≤ 100 * (16*B) * c.D * N.inputs.size^d * L := by
  rw [allCost, positions_size]
  apply shared_bound _ _ _ _ _ 96 _ c.packet hL c.pos c.fit c.small many c.cost
    (costStart_le N s d E hm L hc)
  apply few s E _ hm
  intro x _ h
  exact Std.le_trans (OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (Std.le_of_lt pos))
    (of_decide_eq_true h)

theorem cost_le (pos : 0 < γ) (hm : mass s E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) (many : d ≤ B) :
    (allCost N s c B : A) * γ ≤ ((100*16*2305*B*N.inputs.size^d*L : Nat) : A) * R := by
  let T := 100*16*B*N.inputs.size^d*L
  have h : allCost N s c B ≤ T*c.D :=
    Nat.le_trans (budget N s c E pos hm hL hc many) (Nat.le_of_eq (by unfold T; grind))
  have up := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R := A) _ _ h) (Std.le_of_lt pos)
  rw [Semiring.natCast_mul, Semiring.mul_assoc] at up
  have last := OrderedRing.mul_le_mul_of_nonneg_left c.size
    (OrderedRing.natCast_nonneg (R := A) (a := T))
  rw [show 100*16*2305*B*N.inputs.size^d*L = T*2305 by unfold T; grind,
    Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2305, Semiring.mul_assoc]
  exact Std.le_trans up last

/-- Lemma A.1 in finite form. The first inequality multiplies the row
count by e^(γd), and the work inequality multiplies the cost by γ.
The code is independent of the batch size and all input data. -/
theorem shared_scans [DecidableEq I] [DecidableEq J]
    (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ i, s i ≤ R)
    (hm : mass s E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hd : 0 < d) (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) :
    ((requested s N.outputs.entries γ d).length : A) * E.e ((d:A)*γ) ≤
      mass s E N.outputs.entries ^ d ∧
    ∃ c : Code K γ R d, ∀ B ≥ d,
      (allCost N s c B : A)*γ ≤ ((100*16*2305*B*N.inputs.size^d*L : Nat) : A)*R ∧
      ∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
        (d:A)*γ ≤ value s row → allBatches N s c X i row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t) := by
  obtain ⟨code⟩ := construct (K := K) pos hγ hd
  exact ⟨count s E _ _ _, code, fun _ many => ⟨cost_le N s code E pos hm hL hc many,
    allBatches_correct N s code (Std.lt_of_lt_of_le pos hγ) cap⟩⟩

section Single
variable [DecidableEq I] [DecidableEq J]

/-- Compute one table per cyclic start, then select one successful
copy of each requested row. No packetization is used in this case. -/
def single (d : Nat) (X : List J → K) : List I → K :=
  let tables := (List.range d).map fun i => (i, runStart N s d X i)
  fun row =>
    match (List.range d).find? (mask s row) with
    | none => 0
    | some i => lookup i (fun _ => 0) tables row

def singleCost (d : Nat) := d * costStart N s d

theorem single_correct (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ i, s i ≤ R)
    (hd : 0 < d) (X : List J → K) (row : List I) (len : row.length = d)
    (want : (d:A)*γ ≤ value s row) :
    single N s d X row =
      sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X t) := by
  have high := coverage s (Std.lt_of_lt_of_le pos hγ) cap row (by rwa [len])
  rw [len] at high
  unfold single
  split
  · rename_i empty
    have zero : (List.range d).countP (mask s row) = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro h
      obtain ⟨i,hi,hgood⟩ := List.countP_pos_iff.mp h
      exact List.find?_eq_none.mp empty i hi hgood
    rw [zero, Semiring.natCast_zero, Semiring.zero_mul] at high
    have contr := OrderedRing.mul_pos (OrderedRing.pos_natCast_of_pos (R := A) d hd) pos
    grind
  · rename_i i found
    have mem := List.mem_of_find?_eq_some found
    have hr : row ∈ words N.outputs.entries d :=
      (mem_words _ _ _).mpr ⟨len, fun k _ => N.outputs.covers k⟩
    rw [lookup_map _ (fun j => runStart N s d X j) _ mem,
      runStart_correct N s d X row hr (List.mem_range.mp mem) (List.find?_some found),
      tensor_expansion, len]

theorem single_array (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ i, s i ≤ R)
    (hm : mass s E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hd : 0 < d) (hc : N.cost ≤ N.inputs.size*L) :
    singleCost N s d ≤ 2*d*N.inputs.size^d*L ∧
    ∀ (X : List J → K) (row : List I), row.length = d → (d:A)*γ ≤ value s row →
      single N s d X row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X t) := by
  exact ⟨Nat.le_trans (Nat.mul_le_mul_left d (costStart_le N s d E hm L hc))
    (Nat.le_of_eq (by grind)), single_correct N s pos hγ cap hd⟩

end Single

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] [DecidableLE A] in
theorem exp_power (γ : A) (d : Nat) : E.e ((d:A)*γ) = (E.e γ)^d := by
  induction d with
  | zero => rw [Semiring.natCast_zero, Semiring.zero_mul, E.zero, Semiring.pow_zero]
  | succ d ih =>
    rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul, E.add, ih, Semiring.pow_succ]

theorem count_bound (rows : List I) (γ : A) (d : Nat) :
    ((requested s rows γ d).length : A) ≤ (mass s E rows * E.e (-γ))^d := by
  have h := OrderedRing.mul_le_mul_of_nonneg_right (count s E rows γ d)
    (E.nonneg ((d:A)*(-γ)))
  rw [Semiring.mul_assoc, ← E.add, show (d:A)*γ + (d:A)*(-γ) = 0 by grind,
    E.zero, Semiring.mul_one, exp_power] at h
  rw [CommSemiring.mul_pow]
  exact h

/-- All three conclusions of Lemma A.1, including the single-array
bound, the shared scan algorithm and the exponential count bound. -/
theorem lemma_B1 [DecidableEq I] [DecidableEq J]
    (pos : 0 < γ) (hγ : γ ≤ R) (cap : ∀ i, s i ≤ R)
    (hm : mass s E N.outputs.entries * 2 ≤ (N.inputs.size:A))
    (hd : 0 < d) (hL : 0 < L) (hc : N.cost ≤ N.inputs.size*L) :
    ((requested s N.outputs.entries γ d).length : A) ≤
      (mass s E N.outputs.entries * E.e (-γ))^d ∧
    singleCost N s d ≤ 2*d*N.inputs.size^d*L ∧
    (∀ (X : List J → K) (row : List I), row.length = d → (d:A)*γ ≤ value s row →
      single N s d X row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X t)) ∧
    ∃ code : Code K γ R d, ∀ B ≥ d,
      (allCost N s code B : A)*γ ≤ ((100*16*2305*B*N.inputs.size^d*L : Nat) : A)*R ∧
      ∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
        (d:A)*γ ≤ value s row → allBatches N s code X i row =
        sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t) := by
  obtain ⟨cost,correct⟩ := single_array N s E pos hγ cap hm hd hc
  exact ⟨count_bound s E _ γ d, cost, correct, (shared_scans N s E pos hγ cap hm hd hL hc).2⟩

end ThinMatmul.WeightedScan
