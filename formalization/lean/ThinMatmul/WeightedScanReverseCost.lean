import ThinMatmul.WeightedScanReverse

/-!
# Charging only the live scatter ports

The outputs scattered into the transpose of layer j are indexed by
retained prefixes of length j+1. They are therefore paid for by the
same geometric series as the forward invocations, shifted by one.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.WeightedRows ThinMatmul.ScanCost
open ThinMatmul.Transpose (Network Gate)
open ThinMatmul.ScanCircuit (words_length)
attribute [local instance] Semiring.natCast

universe u v
variable {I J : Type} {A : Type v} [CommRing A] {K : Type u}
variable [LE A] [DecidableLE A]
variable (C : Network K J I) (rate : I → A) (d : Nat)

def extensions (l : List (List I)) : List (List I) :=
  l.flatMap fun p => (ports C rate p).map fun i => p++[i]

theorem extensions_nodup (l : List (List I)) (nd : l.Nodup) :
    (extensions C rate l).Nodup := by
  unfold extensions
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih nd.2, ?_⟩
    · have hp : (ports C rate p).Nodup := C.outDistinct.filter _
      rw [List.Nodup, List.pairwise_map]
      exact hp.imp fun ne eq => ne (by simpa using eq)
    · intro a ha b hb eq
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
      have e : p = q := by simpa only [List.dropLast_concat] using congrArg List.dropLast eq
      exact nd.1 (e ▸ hq)

theorem extensions_bound (j : Nat) :
    (extensions C rate ((words C.outputs.entries j).filter (keep rate))).length ≤
      retained C rate (j+1) := by
  apply List.Nodup.length_le_of_subset (extensions_nodup C rate _
    ((words_nodup _ C.outDistinct j).filter _))
  intro w hw
  obtain ⟨p,hp,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
  refine List.mem_filter.mpr ⟨?_,(List.mem_filter.mp hi).2⟩
  have plen := ((mem_words _ _ _).mp (List.mem_filter.mp hp).1).1
  exact (mem_words _ _ _).mpr ⟨by simp [plen], fun x _ => C.outputs.covers x⟩

def scatterAt (j : Nat) :=
  ((keys C rate d j).map fun key => (ports C rate key.1).length).sum

theorem scatterAt_le (j : Nat) :
    scatterAt C rate d j ≤ retained C rate (j+1) * C.inputs.size^(d-(j+1)) := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (extensions_bound C rate j))
  apply Nat.le_of_eq
  unfold scatterAt keys extensions
  generalize (words C.outputs.entries j).filter (keep rate) = l
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.flatMap_cons,
      List.length_append, List.length_map, Nat.add_mul, List.map_map]
    simp only [Function.comp_def, List.map_const', List.sum_replicate_nat, words_length,
      Schedule.size, Nat.mul_comm]

private theorem shift (f : Nat → Nat) (n : Nat) :
    f 0 + ((List.range n).map (fun j => f (j+1))).sum =
      ((List.range n).map f).sum + f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    omega

def backCostStart :=
  ((List.range d).map fun j =>
    (keys C rate d j).length * (C.transpose.gates.map Gate.cost).sum).sum +
  ((List.range d).map (scatterAt C rate d)).sum

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

omit [LT A] [LawfulOrderLT A] [OrderedRing A] in
theorem retained_zero : retained C rate 0 = 1 := by
  simp [retained, words, keep, mask, CyclicScans.succeeds, CyclicScans.partialSum,
    Std.le_refl]

theorem scatter_bound (E : Exponential A)
    (hm : mass rate E C.outputs.entries * 2 ≤ (C.inputs.size:A)) :
    ((List.range d).map (scatterAt C rate d)).sum ≤ 2 * C.inputs.size^d := by
  let f := level (retained C rate) C.inputs.size 1 d
  have small (j : Nat) : retained C rate j * 2^j ≤ C.inputs.size^j :=
    few rate E C.outputs.entries hm j (keep rate) (fun _ _ => keep_nonneg rate)
  have e0 : f 0 = C.inputs.size^d := by simp [f, level, retained_zero]
  have ed : f d ≤ C.inputs.size^d := by
    simp only [f, level, Nat.sub_self, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) (small d)
  have sum : ((List.range d).map f).sum ≤ 2 * C.inputs.size^d := by
    simpa only [Nat.mul_one, f, work] using work_bound (retained C rate) C.inputs.size 1 d
      (fun j _ => small j)
  have h := shift f d
  apply Nat.le_trans (m := ((List.range d).map (fun j => f (j+1))).sum) _ (by omega)
  generalize List.range d = l
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    exact Nat.add_le_add (by simpa only [f, level, Nat.mul_one] using scatterAt_le C rate d j) ih

theorem backCostStart_le (E : Exponential A)
    (hm : mass rate E C.outputs.entries * 2 ≤ (C.inputs.size:A))
    (L : Nat) (hL : 0 < L) (hc : C.cost ≤ C.inputs.size*L) :
    backCostStart C rate d ≤ 4 * (C.inputs.size^d * L) := by
  have cg : (C.transpose.gates.map Gate.cost).sum ≤ C.inputs.size*L := by
    have ht := C.cost_transpose
    unfold Network.cost at ht hc
    rw [show C.transpose.inputs = C.outputs from rfl] at ht
    omega
  have step := layer_cost_le C rate d _ L cg
  have bound := Nat.le_trans step (work_bound _ _ _ _ fun j _ =>
    few rate E C.outputs.entries hm j (keep rate) (fun _ _ => keep_nonneg rate))
  have scatter := scatter_bound C rate d E hm
  have := Nat.le_mul_of_pos_right (C.inputs.size^d) hL
  unfold backCostStart
  omega

end ThinMatmul.WeightedScan
