import ThinMatmul.LayerInitial

/-!
# Splitting an even tensor power

Enumerating the two halves independently gives the same sum as the
full tensor power. The proof works on arbitrary input arrays.
-/

namespace ThinMatmul.Layer.Initial
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.MultiState ThinMatmul.BatchRestriction ThinMatmul.PackedDigit
universe u
variable {K : Type u} [Field K] {s r p : Nat} (h : s = r+r)

def firstHalf (x : Word s (Fin p)) : Word r (Fin p) :=
  fun i => x ⟨i.val,by omega⟩

def lastHalf (x : Word s (Fin p)) : Word r (Fin p) :=
  fun i => x ⟨r+i.val,by omega⟩

def join (x y : Word r (Fin p)) : Word s (Fin p) :=
  fun i => if lt : i.val < r then x ⟨i.val,lt⟩ else y ⟨i.val-r,by omega⟩

@[simp] theorem first_join (x y : Word r (Fin p)) :
    firstHalf h (join h x y) = x := by
  funext i
  simp [firstHalf,join,i.isLt]

@[simp] theorem last_join (x y : Word r (Fin p)) :
    lastHalf h (join h x y) = y := by
  funext i
  simp [lastHalf,join,show ¬r+i.val < r by omega]

theorem halves_perm (p : Nat) :
    ((PackedDigit.cross (indices (Schedule.fin p) r) (indices (Schedule.fin p) r)).map
      (fun x => join h x.1 x.2)).Perm (indices (Schedule.fin p) s) := by
  have nd := indices_nodup (Schedule.fin p) (List.nodup_finRange _) r
  apply onto
  · rw [List.Nodup,List.pairwise_map]
    apply (cross_nodup nd nd).imp
    intro i j ne e
    exact ne (Prod.ext (by simpa using congrArg (firstHalf h) e)
      (by simpa using congrArg (lastHalf h) e))
  · exact fun _ _ => indices_cover _ _
  · rw [List.length_map,cross_length,indices_size,indices_size,← Nat.pow_add,h]

theorem halves_prod (M : Power.Square K p) (z : Word s (Fin p)) (x y : Word r (Fin p)) :
    prod (fun i => M.mat (z i) (join h x y i)) =
      prod (fun i => M.mat (firstHalf h z i) (x i)) *
      prod (fun i => M.mat (lastHalf h z i) (y i)) := by
  subst s
  have split : List.ofFn (fun i => M.mat (z i) (join rfl x y i)) =
      List.ofFn (fun i => M.mat (firstHalf rfl z i) (x i)) ++
      List.ofFn (fun i => M.mat (lastHalf rfl z i) (y i)) := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn
      funext i
      exact congrArg (M.mat _) (congrFun (first_join rfl x y) i)
    · apply congrArg List.ofFn
      funext i
      exact congrArg (M.mat _) (congrFun (last_join rfl x y) i)
  unfold prod
  letI : Std.LeftIdentity (fun x y : K => x*y) 1 := ⟨⟩
  letI : Std.LawfulLeftIdentity (fun x y : K => x*y) 1 := ⟨Semiring.one_mul⟩
  letI : Std.Associative (fun x y : K => x*y) := ⟨Semiring.mul_assoc⟩
  rw [split,List.prod_append]

theorem halves_sum (M : Power.Square K p) (z : Word s (Fin p)) (v : Word s (Fin p) → K) :
    total (indices (Schedule.fin p) r) (fun x =>
      prod (fun i => M.mat (firstHalf h z i) (x i)) *
      total (indices (Schedule.fin p) r) (fun y =>
        prod (fun i => M.mat (lastHalf h z i) (y i)) * v (join h x y))) =
    total (indices (Schedule.fin p) s) (fun w => prod (fun i => M.mat (z i) (w i)) * v w) := by
  rw [← total_perm _ (halves_perm h p),total_map,total_cross]
  apply total_congr
  intro x _
  rw [through_total _ _ (fun u => prod (fun i => M.mat (firstHalf h z i) (x i)) * u)
    (Semiring.left_distrib _)]
  apply total_congr
  intro y _
  rw [halves_prod,Semiring.mul_assoc]

end ThinMatmul.Layer.Initial
