import ThinMatmul.PanelIndex
import ThinMatmul.ScanCircuitReverse

/-!
# One digit of a marginal scan

The base network scatters into the digit registers, accumulates
their sum into a fresh register, and exposes all registers. Its
tensor coefficients test agreement on the fixed coordinates.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Transpose ThinMatmul.ScanCircuit
universe u
variable {D : Type} {d : Nat} {K : Type u} [CommRing K] (alpha : Schedule D)
  (nd : alpha.entries.Nodup)

theorem options_nodup (hd : alpha.entries.Nodup) : (options alpha).entries.Nodup := by
  refine List.nodup_cons.mpr ⟨by simp, ?_⟩
  rw [List.Nodup,List.pairwise_map]
  exact hd.imp fun h e => h (Option.some.inj e)

variable [DecidableEq D]

def digitNetwork (K : Type u) : Network K D (Option D) where
  Reg := Option D
  eqReg := inferInstance
  regs := options alpha
  distinct := options_nodup alpha nd
  inputs := alpha
  outputs := options alpha
  inDistinct := nd
  outDistinct := options_nodup alpha nd
  input := some
  output := id
  gates := alpha.entries.map fun j => .add none (some j)

omit [CommRing K] in
theorem digit_cost :
    (digitNetwork alpha nd K).cost = alpha.size * 2 := by
  simp [Network.cost,digitNetwork,Gate.cost,Function.comp_def,
    List.map_const',List.sum_replicate_nat,Schedule.size,Nat.mul_two]

theorem digit_scatter (l : List D) (x : D → K) (v : Option D → K) (r : Option D) :
    l.foldl (fun a i => put a (some i) (a (some i) + x i)) v r =
      v r + total l (fun i => if r = some i then x i else 0) := by
  induction l generalizing v with
  | nil => simp [AddCommMonoid.add_zero]
  | cons i l ih =>
    rw [List.foldl_cons,ih,total_cons]
    by_cases h : r = some i <;> simp [put,h] <;> grind

theorem digit_init (hd : alpha.entries.Nodup) (x : D → K) (r : Option D) :
    scatter some x alpha.entries r = match r with | some i => x i | none => 0 := by
  rw [scatter,digit_scatter,AddCommMonoid.zero_add]
  cases r with
  | none => simp [total_zero]
  | some j =>
    simp only [Option.some.injEq]
    refine Eq.trans ?_ ((total_delta _ hd j (x j)).trans (ite_eq_left (alpha.covers j)))
    apply total_congr
    intro i _
    split <;> simp_all

theorem digit_fold (l : List D) (v : Option D → K) (r : Option D) :
    (l.map fun j => Gate.add none (some j)).foldl Gate.run v r =
      if r = none then v none + total l (fun j => v (some j)) else v r := by
  induction l generalizing v with
  | nil => cases r <;> simp [AddCommMonoid.add_zero]
  | cons i l ih =>
    rw [List.map_cons,List.foldl_cons,ih,total_cons]
    cases r <;> simp [Gate.run,put] <;> grind

theorem digit_value (x : D → K) (r : Option D) :
    (digitNetwork alpha nd K).eval x r =
      match r with | some i => x i | none => total alpha.entries x := by
  change (alpha.entries.map fun j => Gate.add none (some j)).foldl Gate.run
    (scatter some x alpha.entries) r = _
  rw [digit_fold]
  cases r <;> simp [digit_init alpha nd,AddCommMonoid.zero_add]

theorem digit_matrix (r : Option D) (j : D) :
    matrix (digitNetwork alpha nd K) r j =
      if (if r.isNone then none else some j) = r then 1 else 0 := by
  rw [matrix,digit_value]
  cases r with
  | some i => simp [basis,put,eq_comm]
  | none =>
    unfold basis put
    have h : (fun i => if i = j then (1 : K) else 0) =
        (fun i => if j = i then 1 else 0) := by funext i; simp [eq_comm]
    rw [h,total_delta _ nd,ite_eq_left (alpha.covers j)]
    simp

theorem digit_coeff (k : Key d D) (x : Word d D) :
    coeff (matrix (digitNetwork alpha nd K)) (List.ofFn k) (List.ofFn x) =
      if clip (free k) x = k then 1 else 0 := by
  induction d with
  | zero =>
    have h : clip (free k) x = k := by funext i; exact Fin.elim0 i
    simp [coeff,h]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    let l := fun i : Fin d => k i.succ
    let y := fun i : Fin d => x i.succ
    change matrix _ (k 0) (x 0) * coeff _ (List.ofFn l) (List.ofFn y) = _
    rw [digit_matrix,ih]
    have e : clip (free k) x = k ↔
        (if (k 0).isNone then none else some (x 0)) = k 0 ∧ clip (free l) y = l := by
      rw [funext_iff,Fin.forall_fin_succ,funext_iff]
      rfl
    simp only [e]
    split <;> split <;> simp_all [Semiring.zero_mul,Semiring.one_mul]

end ThinMatmul.Panel

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery ThinMatmul.ScanCircuit Lean.Grind
universe u
variable {D : Type} {d B : Nat} {K : Type u} [CommRing K] (alpha : Schedule D)
  (nd : alpha.entries.Nodup) [DecidableEq D]

def unlist (X : Word d D → K) (l : List D) : K :=
  if h : l.length = d then X (fun i => l[i.val]'(by omega)) else 0

omit [DecidableEq D] in
theorem unlist_eq (X : Word d D → K) (x : Word d D) :
    unlist X (List.ofFn x) = X x := by simp [unlist]

structure Scanner (alpha : Schedule D) (d B : Nat) (K : Type u) where
  forward : (Fin B → Word d D → K) → Fin B → Key d D → K
  backward : (Fin B → Key d D → K) → Fin B → Word d D → K
  forwardCost : Nat
  backwardCost : Nat

def dual (X : Key d D → K) (x : Word d D) :=
  total (extra alpha d) (fun k => if clip (free k) x = k then X k else 0)

def Scanner.Valid {alpha : Schedule D} (S : Scanner alpha d B K) (L : Nat) : Prop :=
  S.forwardCost ≤ L * B * alpha.size^d ∧
  S.backwardCost ≤ L * B * alpha.size^d ∧
  (∀ X j k, k ∈ extra alpha d →
    S.forward X j k = marginal (indices alpha d) (X j) k) ∧
  (∀ Y j x, S.backward Y j x = dual alpha (Y j) x)

omit [DecidableEq D] in
theorem marked (k : Key d D) :
    k ∈ extra alpha d ↔ ScanCost.cutoff (1*d) 8 ≤ (List.ofFn k).countP Option.isNone := by
  simp [extra,indices_cover,ScanCost.cutoff_le_iff,counted_free,Nat.mul_comm]

theorem digit_forward (X : Word d D → K) (k : Key d D) :
    sumOn (WeightedRows.words alpha.entries d)
      (fun t => coeff (matrix (digitNetwork alpha nd K)) (List.ofFn k) t * unlist X t) =
    marginal (indices alpha d) X k := by
  rw [← indices_roundtrip]
  change total _ _ = _
  rw [total_map]
  apply total_congr
  intro x _
  rw [digit_coeff,unlist_eq]
  split <;> simp [Semiring.one_mul,Semiring.zero_mul]

omit [DecidableEq D] in
theorem extra_roundtrip (d : Nat) :
    (extra alpha d).map List.ofFn =
    (WeightedRows.words (options alpha).entries d).filter
      (fun w => decide (ScanCost.cutoff (1*d) 8 ≤ w.countP Option.isNone)) := by
  rw [← indices_roundtrip,List.filter_map]
  unfold extra
  simp [Function.comp_def,ScanCost.cutoff_le_iff,counted_free,Nat.mul_comm]

theorem digit_reverse (Y : Key d D → K) (x : Word d D) :
    sumOn ((WeightedRows.words (options alpha).entries d).filter
      (fun w => decide (ScanCost.cutoff (1*d) 8 ≤ w.countP Option.isNone)))
      (fun w => coeff (matrix (digitNetwork alpha nd K)) w (List.ofFn x) * unlist Y w) =
    dual alpha Y x := by
  rw [← extra_roundtrip]
  change total _ _ = _
  rw [total_map]
  apply total_congr
  intro k _
  rw [digit_coeff,unlist_eq]
  split <;> simp [Semiring.one_mul,Semiring.zero_mul]

end ThinMatmul.Panel
