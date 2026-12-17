import ThinMatmul.BinaryRefinement
import ThinMatmul.BinarySlots

/-!
# The binary type is at least as large after counting dot coordinates

The four-label words decompose into the binary exchange pattern
and the arrangement of the remaining three ordinary labels. The
refined type occupies a subset of the ordinary dot words. This
comparison precedes both digit rounding and disposal of partial
copy and dot groups.
-/
namespace ThinMatmul.BinaryBatch
open ThinMatmul.Population ThinMatmul.Interpolate
variable {s p : Nat} {v w : Labels s}

def ordinary (l : Letters) : Letters :=
  List.replicate (l.count 0) 0 ++ List.replicate (l.count 1) 1 ++ List.replicate (l.count 2) 2

theorem length_ordinary (l : Letters) :
    (ordinary l).length = l.length - l.count 3 := by
  simp only [ordinary,List.length_append,List.length_replicate]
  have := count_sum l
  omega

theorem denominator_ordinary (l : Letters) :
    denominator l = denominator (ordinary l) * fact (l.count 3) := by
  simp [ordinary,denominator,List.count_replicate,fact]

theorem binary_count (hw : Binary w) :
    (List.ofFn w).count 0 = s - (List.ofFn w).count 3 ∧
    denominator (List.ofFn w) = fact ((List.ofFn w).count 0) * fact ((List.ofFn w).count 3) := by
  have middle (i : Fin 4) (h : i ≠ 0) (g : i ≠ 3) : (List.ofFn w).count i = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
    exact (hw j).elim h g
  have one := middle 1 (by decide) (by decide)
  have two := middle 2 (by decide) (by decide)
  have z := count_sum (List.ofFn w)
  rw [List.length_ofFn] at z
  exact ⟨by omega,by simp [denominator,one,two,fact]⟩

theorem decompose (hw : Binary w) (same : (List.ofFn v).count 3 = (List.ofFn w).count 3) :
    (typeWords v).length = (typeWords w).length *
      (arrangements ((List.ofFn w).count 0) (ordinary (List.ofFn v))).length := by
  have len : (ordinary (List.ofFn v)).length = (List.ofFn w).count 0 := by
    rw [length_ordinary,List.length_ofFn,same,(binary_count hw).1]
  have pos : 0 < denominator (List.ofFn v) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [word_count v,denominator_ordinary,same,Nat.mul_assoc,← Nat.mul_assoc _ _ (fact _),
    arrangements_count len,← (binary_count hw).2,word_count w]

theorem ordinary_volume (p : Nat) (l : Letters) :
    (arrangements (ordinary l).length (ordinary l)).length * p^(l.count 0) ≤
    (p+2)^(ordinary l).length := by
  let f := fun i : Fin 4 => if i = 0 then p else if i = 3 then 0 else 1
  have sum : f 0 + f 1 + f 2 + f 3 = p+2 := by simp [f]
  have prod : ((ordinary l).map f).prod = p^(l.count 0) := by
    simp [ordinary,f,List.prod_replicate_nat]
  have e := arrangement_volume f (l := ordinary l) rfl
  rw [prod,sum] at e
  exact e

theorem compare (p : Nat) (hw : Binary w)
    (same : (List.ofFn v).count 3 = (List.ofFn w).count 3) :
    (typeWords w).length ≤ (typeWords v).length ∧
    (typeWords v).length * p^((List.ofFn v).count 0) ≤
      (typeWords w).length * (p+2)^((List.ofFn w).count 0) := by
  have len : (ordinary (List.ofFn v)).length = (List.ofFn w).count 0 := by
    rw [length_ordinary,List.length_ofFn,same,(binary_count hw).1]
  rw [decompose hw same,← len]
  have e := (arrangement_spec (l := ordinary (List.ofFn v)) rfl _).mpr (List.Perm.refl _)
  rw [Nat.mul_assoc]
  exact ⟨Nat.le_mul_of_pos_right _ (List.length_pos_of_mem e),
    Nat.mul_le_mul_left _ (ordinary_volume p _)⟩

end ThinMatmul.BinaryBatch
