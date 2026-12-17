import GroupSize
import RootCompletion

/-!
# Physical bounds at an arbitrary cut of the packed restriction

Tests from the remaining maps force all dot and polynomial lengths
to be positive. The preceding maps then bound the schedule sizes by
the original ones. Both estimates hold for any reader choice.
-/
namespace ThinMatmul.BudgetTransfer.Packed
open GroupSize (xs ys zs Regular Positive)
open IntegralAlgebra (K Prepared activeCopies spareProducts)
open IntegralAlgebra.Initial (radius reserve matrixRows matrixSize)
open PackedBranch (Shapes config)
open MultiState (Config Shape schedule)
open MultiTensor (Restriction)
open SmoothOrders (Reserved needed maxBits lengthAt)
open SingleRun (Three)
open SingleRun.Spare (reserved)
open RunLoans (final)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {s m n d p L : ℕ} {a : Three n d μ}

theorem regular (b : Packed L a plain) : Regular b.roots := by
  intro i
  change b.path.y+b.path.u+1+1 = b.path.y+1+(b.path.u+1)
  omega

theorem nonzero (hm : 0 < m) : (0 : K hm) ≠ 1 := by
  intro h
  have e : (IntegralAlgebra.hom hm).map 0 = (IntegralAlgebra.hom hm).map 1 := by
    rw [(IntegralAlgebra.hom hm).zero,(IntegralAlgebra.hom hm).one,h]
  let D := (IntegralAlgebra.tower m).D
  have f : D.embed 0 = D.embed 1 := (IntegralAlgebra.extension hm).inj e
  have g := congrArg (D.coord D.index) f
  rw [D.retract,D.retract] at g
  exact zero_ne_one g

theorem active_positive (b : Packed L a plain) : 0 < activeCopies L a :=
  Nat.pos_of_mul_pos_left (b.positive.trans_le
    (b.path.built.restored (le_trans (by decide) b.enough)))

/-- The same unpadded allowance suffices for all three original schedules. -/
def rawSize (L n d : ℕ) :=
  SingleRun.Spare.start L n d * 2^(2*L*d) * Prepared.cap n ^ (2*d)

private theorem flat_size {u : ℕ} (h : u ≤ Prepared.cap n) :
    (schedule (SingleRun.Spare.start L n d) (2^(L*d)) (2^(L*d))
      (fun _ : Fin (2*d) => u)).length ≤ rawSize L n d := by
  simp only [schedule,PackedDigit.cross_length,List.length_finRange,
    BatchRestriction.axes_length,List.ofFn_const,List.prod_replicate_nat,rawSize]
  rw [show 2*L*d = L*d+L*d by ring,pow_add]
  simp only [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left h _)))

theorem start_bounds (b : Packed L a plain) :
    let D := Prepared.startConfig L n b.roots
    (xs D).length ≤ rawSize L n d ∧ (ys D).length ≤ rawSize L n d ∧
      (zs D).length ≤ rawSize L n d := by
  have h : b.path.y + b.path.u + 1 ≤ Prepared.cap n := by
    rw [b.path.size]
    exact Nat.le_add_right _ _
  exact ⟨flat_size h,flat_size (by omega : b.path.y+1 ≤ Prepared.cap n),
    flat_size (by omega : b.path.u+1 ≤ Prepared.cap n)⟩

theorem matrix_exact (L n d : ℕ) :
    (radius n+1)^(reserve n d) * rawSize L n d = (matrixRows L n d).size := by
  rw [matrixSize,space_eq]
  unfold rawSize IntegralAlgebra.Initial.countSlots Prepared.cap
  ac_rfl

theorem vector_fits (L n d : ℕ) :
    reserved n d * rawSize L n d ≤ spareProducts L n d := by
  refine (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos (L*d))).trans_eq ?_
  unfold rawSize Prepared.cap spareProducts
  rw [show 2*L*d = L*d+L*d by ring,pow_add]
  ac_rfl

variable (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

abbrev finalTensor :=
  OuterBlocks.simultaneous (K R.1) (activeCopies L a) (final L a 1) (final L a 2) (final L a 0)

include b in
theorem suffix_positive (D : Config s)
    (post : Restriction (D.tensor (K R.1)) (finalTensor (L:=L) R)) : Positive D :=
  GroupSize.positive post (nonzero R.1) b.active_positive b.paid.1.xp b.paid.1.yp b.paid.1.kp

theorem boundary_raw (D : Config s) (reg : Regular D.factors)
    (pre : Restriction ((Prepared.startConfig L n b.roots).tensor (K R.1)) (D.tensor (K R.1)))
    (post : Restriction (D.tensor (K R.1)) (finalTensor (L:=L) R)) :
    (xs D).length ≤ rawSize L n d ∧ (ys D).length ≤ rawSize L n d ∧
      (zs D).length ≤ rawSize L n d := by
  obtain ⟨x,y,z⟩ := GroupSize.sizes pre (nonzero R.1) reg (b.suffix_positive R D post)
  obtain ⟨u,v,w⟩ := b.start_bounds
  exact ⟨x.trans u,y.trans v,z.trans w⟩

theorem boundary (D : Config s) (reg : Regular D.factors)
    (pre : Restriction ((Prepared.startConfig L n b.roots).tensor (K R.1)) (D.tensor (K R.1)))
    (post : Restriction (D.tensor (K R.1)) (finalTensor (L:=L) R)) :
    (radius n+1)^(reserve n d) * (xs D).length ≤ (matrixRows L n d).size ∧
    reserved n d * (ys D).length ≤ (b.formula R choice).terms ∧
    reserved n d * (zs D).length ≤ (b.formula R choice).terms := by
  obtain ⟨x,y,z⟩ := b.boundary_raw R D reg pre post
  have e : (b.formula R choice).terms = spareProducts L n d :=
    b.path.built.spare_terms R b.paid b.path.matchJobs (le_trans (by decide) b.enough) choice
  rw [e,← matrix_exact]
  exact ⟨Nat.mul_le_mul_left _ x,(Nat.mul_le_mul_left _ y).trans (vector_fits ..),
    (Nat.mul_le_mul_left _ z).trans (vector_fits ..)⟩

end
end ThinMatmul.BudgetTransfer.Packed
