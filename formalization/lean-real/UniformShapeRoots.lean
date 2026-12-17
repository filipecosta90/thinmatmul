import UniformShapeTime
import RamRoots
/-! The three template dimensions can be recovered by integer powering
from the rounded dimensions themselves. The bound includes the checks
on all trial values, even when the inner dimension is the largest. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real WordRAM Straight
open PackedRam (RoundedRoot)
variable {t d e f : ℕ} {z p q r x u : ℝ} {P : ParserCharge} {T : Tariff}

theorem rounded (ht : 0<t) (p x : ℝ) :
    RoundedRoot (side (p*x)) t (side (p*(x/t))) := by
  refine ⟨scale_le ht p x,?_⟩
  let j := side (p*(x/t))
  have hj : 1 ≤ j := side_pos _
  have small : ((j-1:ℕ):ℝ) < (2:ℝ)^(p*(x/t)) := by
    rw [Nat.cast_sub hj,Nat.cast_one]
    have cap : (j:ℝ) < (2:ℝ)^(p*(x/t))+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have bound := pow_lt_pow_left₀ small (Nat.cast_nonneg _) ht.ne'
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    show p*(x/t)*t = p*x by field_simp] at bound
  apply Nat.cast_lt (α:=ℝ) |>.mp
  rw [Nat.cast_pow]
  exact bound.trans_le (low_side _)

theorem root_side (ht : 0<t) (p x : ℝ) :
    WordRAM.root (side (p*x)) t = side (p*(x/t)) :=
  (root_at ht (rounded ht p x)).1

def rootRate (t : ℕ) := (32+t)*9

structure Roots (t d e f : ℕ) (z : ℝ) : Prop where
  price : (rootTime d e f t:ℝ) ≤ rootRate t*z
  peak : ∀ j ∈ [d,e,f], ((seek j t j 0).peak:ℝ) ≤ ((2^t:ℕ):ℝ)*z

theorem loop {j : ℕ} (hj : 0<j) (ht : 0<t) :
    (seek j t j 0).checks ≤ j+1 ∧ (seek j t j 0).peak ≤ 2^t*j := by
  obtain ⟨c,b⟩ := (root_at ht (root_ok hj ht)).2
  have low := (Nat.le_self_pow ht.ne' (root j t-1)).trans_lt (root_ok hj ht).2
  exact ⟨by omega,b⟩

theorem scans (ht : 0<t) (hd : 0<d) (he : 0<e) (hf : 0<f)
    (le : (d:ℝ) ≤ z) (mid : (e:ℝ) ≤ z) (ri : (f:ℝ) ≤ z) :
    Roots t d e f z := by
  have work {j : ℕ} (hj : 0<j) (cap : (j:ℝ) ≤ z) :
      ((seek j t j 0).checks:ℝ)+1 ≤ 3*z := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (loop hj ht).1
    push_cast at h
    have : (1:ℝ) ≤ j := by exact_mod_cast hj
    linarith
  constructor
  · unfold rootTime rootRate
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [work hd le,work he mid,work hf ri]
  · intro j mem
    have b : 0<j ∧ (j:ℝ)≤z := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact ⟨hd,le⟩
      · exact ⟨he,mid⟩
      · exact ⟨hf,ri⟩
    apply le_trans (Nat.cast_le.mpr (loop b.1 ht).2)
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left b.2 (by positivity)

theorem roots (bill : Paid P T p q r x u) :
    Roots (power P T+3) (side (p*x)) (side (q*x)) (side (r*x)) ((2:ℝ)^(u*x)) := by
  let t := power P T+3
  have ht : 0<t := by unfold t;omega
  let a := side (p*(x/t))
  let b := side (q*(x/t))
  let c := side (r*(x/t))
  let Q := (Mesh.build a b c).P
  have ok : Q.Correct := bill.1
  have ar : area a b c ≤ Q.work :=
    (all_areas ok (side_pos _) (side_pos _) (side_pos _)).trans
      (by unfold Bilinear.work;omega)
  have a₁ : a ≤ Q.work := (Nat.le_mul_of_pos_right a (side_pos _)).trans
    ((le_max_right ..).trans ar)
  have b₁ : b ≤ Q.work := (Nat.le_mul_of_pos_left b (side_pos _)).trans
    ((le_max_left ..).trans ((le_max_left ..).trans ar))
  have c₁ : c ≤ Q.work := (Nat.le_mul_of_pos_left c (side_pos _)).trans
    ((le_max_right ..).trans ar)
  have any (i : ℝ) (small : side (i*(x/t)) ≤ Q.work) :
      (side (i*x):ℝ) ≤ 2^(u*x) := by
    refine le_trans (Nat.cast_le.mpr ((scale_le ht i x).trans
      (Nat.pow_le_pow_left small t))) ?_
    rw [Nat.cast_pow]
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) bill.2.1 t).trans
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    exact le_of_eq (by change (2:ℝ)^(u*(x/t)*t) = _;congr 1;field_simp)
  exact scans ht (side_pos _) (side_pos _) (side_pos _) (any p a₁) (any q b₁) (any r c₁)

end ThinMatmul.Aspect.Mesh.Transition
