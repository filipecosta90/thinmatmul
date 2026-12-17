import ThinMatmul.ReaderPolicyRoomAll
import ThinMatmul.ReaderSwapLoss

/-!
# Counting the actual returned slots after rounding

The chart at a split bijects the active slots with the returned
ones. Thus the loss on the entire local part has exactly the same
relative size as the loss on the rounded shared axis. The lower
bound on the smaller axis allows arbitrary choices of orientation.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}
    {m : Nat} {D : Digits N m} {k : Fin m}

def least (p : Shape N) := min p.v p.w

theorem least_le (p : Shape N) (other : Bool) :
    least p ≤ (p.orient other).v ∧ least p ≤ (p.orient other).w := by
  cases other
  · exact ⟨Nat.min_le_left _ _,Nat.min_le_right _ _⟩
  · exact ⟨Nat.min_le_right _ _,Nat.min_le_left _ _⟩

def lost (c : Safe D k) :=
  ReaderSwap.loss (D.second k) true (D.n k) c.toChoice.activeSize

theorem lost_le (c : Safe D k) : lost c ≤ 16*N^3 :=
  ReaderSwap.loss_bound (D.pos k) (D.small k) _ _ _

theorem child_least (c : Safe D k) (b : Bool) :
    least c.base ≤ least (c.child b) + lost c := by
  have hv : least c.base ≤ (c.child b).v + lost c :=
    Nat.le_trans (least_le _ _).1
      (ReaderSwap.update_lower (D.pos k) (D.second k) b true c.toChoice.activeSize)
  have hw : least c.base ≤ (c.child b).w := (least_le _ _).2
  unfold least at *
  omega

private theorem size_le {I J : Type} (p : Schedule I) (q : Schedule J)
    (nd : p.entries.Nodup) (f : I → J) (g : J → I) (e : ∀ i, g (f i) = i) :
    p.size ≤ q.size := by
  have h : (p.entries.map f).Nodup := List.Pairwise.map f (fun i j ne eq =>
    ne ((e i).symm.trans ((congrArg g eq).trans (e j)))) nd
  have sub : p.entries.map f ⊆ q.entries := fun z _ => q.covers z
  simpa only [Schedule.size,List.length_map] using h.length_le_of_subset sub

theorem size_iso (p q : Shape N) (f : Iso p.Point q.Point) :
    p.schedule.size = q.schedule.size :=
  Nat.le_antisymm (size_le _ _ p.schedule_nd f.run f.undo f.left)
    (size_le _ _ q.schedule_nd f.undo f.run f.right)

def rowsPerIndex (c : Safe D k) :=
  let p := c.base.orient c.other
  p.w * p.monomials.size

theorem before_count (c : Safe D k) :
    c.base.schedule.size = c.toChoice.activeSize * rowsPerIndex c := by
  rw [← size_iso _ _ (c.base.axes c.other)]
  simp only [Shape.schedule,Schedule.size_pair,Schedule.size_fin]
  rfl

theorem after_count (c : Safe D k) (b : Bool) :
    (c.child b).schedule.size =
      ReaderSwap.rounded (D.second k) (D.n k) c.toChoice.activeSize * rowsPerIndex c := by
  rw [← size_iso _ (c.child b) (c.toChoice.active.returns b (c.fits b))]
  simp only [Shape.schedule,Schedule.size_pair,Schedule.size_fin]
  rfl

theorem lost_count (c : Safe D k) (b : Bool) :
    (c.child b).schedule.size + lost c * rowsPerIndex c = c.base.schedule.size := by
  rw [before_count,after_count,← Nat.add_mul]
  change (_ + (c.toChoice.activeSize - _)) * _ = _
  rw [Nat.add_sub_of_le (ReaderSwap.round_loss (D.pos k) (D.second k)
    c.toChoice.activeSize).1]

theorem lost_relative (c : Safe D k) (b : Bool) (hv : N^91 ≤ least c.base) :
    (c.child b).schedule.size ≤ c.base.schedule.size ∧
    N^91 * (c.base.schedule.size - (c.child b).schedule.size) ≤ lost c * c.base.schedule.size := by
  have e := lost_count c b
  have eq : c.base.schedule.size - (c.child b).schedule.size = lost c * rowsPerIndex c := by omega
  refine ⟨by omega,?_⟩
  rw [eq,before_count,← Nat.mul_assoc,Nat.mul_comm (N^91),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans hv (least_le _ _).1))

end ThinMatmul.ReaderPolicy
