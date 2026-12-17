import GroupRefreshOccupation
import GroupRefreshPotential

/-! A bounded-difference estimate on the actual mark and bit histories.
The arbitrary offset is carried through the induction, so it is valid
even though the remainder depends on the new output. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace ThinMatmul.Border.Refresh
open Real
variable {z : Fin 3 → ℝ} {ts : List ℝ} {a : Reward} {c : ℝ}

def localMean (z : Fin 3 → ℝ) (a : Reward) (o : Fin 3) (t : ℝ) :=
  ∑ j, z j*((1-t)*a o j t false+t*a o j t true)

def centered (z : Fin 3 → ℝ) (a : Reward) : Reward :=
  fun o j t b => a o j t b-localMean z a o t

theorem centered_zero (hz : Valid z) (a : Reward) (o : Fin 3) (t : ℝ) :
    localMean z (centered z a) o t = 0 := by
  calc
    _ = ∑ j, (z j*((1-t)*a o j t false+t*a o j t true) - z j*localMean z a o t) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold centered
      ring
    _ = 0 := by
      rw [Finset.sum_sub_distrib,← Finset.sum_mul,hz.2,one_mul]
      exact sub_self _

theorem mean_range (hz : Valid z) (o : Fin 3) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (bounds : ∀ j b, 0 ≤ a o j t b ∧ a o j t b ≤ c) :
    0≤localMean z a o t ∧ localMean z a o t≤c := by
  have ht' := sub_nonneg.mpr hu
  constructor
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg (hz.1 j) (add_nonneg
      (mul_nonneg ht' (bounds j false).1) (mul_nonneg ht (bounds j true).1)))
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ)
    (fun j _ => mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (bounds j false).2 ht')
      (mul_le_mul_of_nonneg_left (bounds j true).2 ht)) (hz.1 j))) ?_
  rw [← Finset.sum_mul,hz.2]
  exact le_of_eq (by ring)

theorem centered_square (hz : Valid z) (o : Fin 3) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (bounds : ∀ j b, 0 ≤ a o j t b ∧ a o j t b ≤ c) (v k : ℝ) :
    (∑ j, z j*((1-t)*((v+centered z a o j t false)^2+k)+
      t*((v+centered z a o j t true)^2+k))) ≤ v^2+c^2+k := by
  let q := centered z a
  have m := mean_range hz o ht hu bounds
  have ub (j : Fin 3) (b : Bool) :
      (v+q o j t b)^2+k ≤ v^2+c^2+k + 2*v*q o j t b := by
    have g := bounds j b
    have x : -c ≤ q o j t b := by unfold q centered; linarith [m.2,g.1]
    have y : q o j t b ≤ c := by unfold q centered; linarith [m.1,g.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr y) (sub_nonneg.mpr x)]
  calc
    _ ≤ ∑ j, (z j*(v^2+c^2+k)+2*v*(z j*((1-t)*q o j t false+t*q o j t true))) := by
      apply Finset.sum_le_sum
      intro j _
      refine (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (ub j false) (sub_nonneg.mpr hu))
        (mul_le_mul_of_nonneg_left (ub j true) ht)) (hz.1 j)).trans_eq ?_
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hz.2,← Finset.mul_sum]
      change 1*(v^2+c^2+k)+2*v*localMean z (centered z a) o t = _
      rw [centered_zero hz]
      ring

theorem centered_second (hz : Valid z) (ht : Ready ts)
    (bounds : ∀ t ∈ ts, ∀ o j b, 0 ≤ a o j t b ∧ a o j t b ≤ c)
    (o : Fin 3) (v : ℝ) :
    expect z ts (fun w => (v+tally (centered z a) ts o w)^2) ≤ v^2+ts.length*c^2 := by
  induction ts generalizing o v with
  | nil => simp [tally]
  | cons t ts ih =>
    have e := ht.head
    have ih' := ih ht.tail (fun u h => bounds u (List.mem_cons_of_mem _ h))
    rw [expect_cons]
    refine le_trans ?_ ((centered_square hz o e.1 (by linarith [e.2])
      (bounds t List.mem_cons_self o) v (ts.length*c^2)).trans_eq ?_)
    · apply Finset.sum_le_sum
      intro j _
      simp only [tally,← add_assoc,Bool.false_eq_true,ite_false,ite_true]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (ih' o _) (by linarith [e.2]))
          (mul_le_mul_of_nonneg_left (ih' j _) e.1)) (hz.1 j)
    rw [List.length_cons]
    push_cast
    ring

end ThinMatmul.Border.Refresh
