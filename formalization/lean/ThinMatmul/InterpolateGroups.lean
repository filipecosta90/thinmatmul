import ThinMatmul.InterpolateDots

/-!
# Exact copy and dot counts for the batch

Each input copy group is a full schedule of T times P^d addresses.
Each dot group reserves s digits of size p+1. Discard incomplete
groups. Output addresses retain the residual group and replace the
reserved part by the held word or the two new dot words.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {a b c r d s m n p I V : Nat}

def T (d m n : Nat) := (Square.schedule d (max m n)).length

theorem T_bounds (d m n : Nat) : 1 ≤ T d m n ∧ T d m n ≤ (8*d*(max m n)^2+1)^3 := by
  refine ⟨?_,(Square.square_test ..).1⟩
  have h : (0,0,0) ∈ Square.schedule d (max m n) := by
    have hi : 0 ∈ interval (-(Square.span d (max m n):Int))
        (2*Square.span d (max m n)+1) := mem_interval.mpr (by omega)
    exact List.mem_filter.mpr ⟨mem_cross.mpr ⟨hi,mem_cross.mpr ⟨hi,hi⟩⟩,by decide⟩
  exact List.length_pos_of_mem h

theorem empty_digits (m n : Nat) : T 0 m n = 1 := by
  have h := T_bounds 0 m n
  exact Nat.le_antisymm (by simpa using h.2) h.1

def copyCount (I d m n : Nat) := I / (T d m n * (m+n-1)^d)
def dotCount (V p s : Nat) := V / (p+1)^s
abbrev OutputCopy (I d m n : Nat) := Fin (copyCount I d m n) × Digits d m
abbrev OutputDot (V p s d n : Nat) := Fin (dotCount V p s) × Digits d n × Digits s p

def outputs (I d m n : Nat) :=
  cross (List.finRange (copyCount I d m n)) (indices (Schedule.fin m) d)

def returned (V d n : Nat) (hp : 0 < p) (w : Labels s) :=
  cross (List.finRange (dotCount V p s)) (cross (indices (Schedule.fin n) d) (dots hp s w))

theorem group_sizes (I V d m n : Nat) (hp : 0 < p) (w : Labels s) :
    copyCount I d m n * (evaluations d m n).length ≤ I ∧
    dotCount V p s * (p+1)^s ≤ V ∧
    (outputs I d m n).Nodup ∧
    (outputs I d m n).length = m^d * (I / (T d m n * (m+n-1)^d)) ∧
    (returned V d n hp w).Nodup ∧
    (returned V d n hp w).length = V / (p+1)^s * n^d * p^((List.ofFn w).count 0) := by
  refine ⟨?_,Nat.div_mul_le_self ..,?_,?_,?_,?_⟩
  · rw [evaluations_size]
    exact Nat.div_mul_le_self ..
  · exact cross_nodup (List.nodup_finRange _) (indices_nodup _ (List.nodup_finRange _) _)
  · rw [outputs,cross_length,List.length_finRange,indices_size,Schedule.size_fin,Nat.mul_comm]
    rfl
  · exact cross_nodup (List.nodup_finRange _)
      (cross_nodup (indices_nodup _ (List.nodup_finRange _) _) (dots_nodup hp w))
  · rw [returned,cross_length,cross_length,List.length_finRange,indices_size,
      Schedule.size_fin,dots_length,← Nat.mul_assoc]
    rfl

theorem whole_groups {L M : Nat} (x y z : Fin L) (i j : Fin M) (W : K) :
    total (List.finRange L) (fun g => total (List.finRange M)
      (fun r => if x=g ∧ y=g ∧ z=g ∧ i=r ∧ j=r then W else 0)) =
    if x=y ∧ y=z ∧ i=j then W else 0 := by
  by_cases e : x=y ∧ y=z ∧ i=j
  · obtain ⟨rfl,rfl,rfl⟩ := e
    refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange _) x W).trans
      ((ite_eq_left (List.mem_finRange _)).trans (by simp)))
    apply total_congr
    intro g _
    by_cases h : x = g
    · simp only [h,true_and,ite_true,and_self]
      rw [total_delta _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]
    · simp [h,total_zero]
  · rw [ite_eq_right e]
    refine Eq.trans ?_ (total_zero (List.finRange L))
    apply total_congr
    intro g _
    refine Eq.trans ?_ (total_zero (List.finRange M))
    apply total_congr
    intro r _
    split <;> grind

end ThinMatmul.Interpolate
