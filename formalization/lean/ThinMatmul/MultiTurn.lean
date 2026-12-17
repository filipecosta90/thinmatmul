import ThinMatmul.MultiFamily

/-! Both moves of a dyadic step as an actual sequence of restrictions.
Choosing Y or Z changes both the remaining lengths and the output counts. -/
namespace ThinMatmul.MultiState
open ThinMatmul.Population ThinMatmul.Dyadic
universe u
variable {K : Type u} {n k : Nat} {a : Turn} {x y z : Nat}
  (pts : Available K n k) (ok : a.step.Valid)
  (hi : a.step.before ≤ 2^n)

theorem first_amount (ok : a.step.Valid) :
    mult a.step true * a.step.h + a.step.h = 2*a.step.before := by
  have h := (Pair.moves ok).2.1
  rw [Nat.add_mul,Nat.one_mul] at h
  exact h

theorem second_amount (ok : a.step.Valid) :
    mult a.step false * a.step.h = 2*a.step.after := by
  obtain ⟨e,_,h,_⟩ := Pair.moves ok
  rw [Nat.add_mul,Nat.one_mul] at h
  change (2*a.step.u-2)*a.step.h = _
  omega

include pts ok hi
theorem first_move (d : Dots) (hx : x+1 = a.step.after) (hy : y+z+1 = a.step.before) :
    Paired K a.v.total n k 4 d ((d.doPair a.firstY n k).doPair a.firstZ n k)
      (pool a.v (x+a.step.h) y z) (pool a.middle x y z) := by
  have u := first_amount ok
  have t := (Pair.moves ok).1
  have ry : Ready a.v.total n a.firstY z x y := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step true * a.step.h = _; omega⟩
  have rz : Ready a.v.total n a.firstZ y x z := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step true * a.step.h = _; omega⟩
  have q := ((ry.firstY pts d rfl).add (rz.firstZ pts _ rfl)).more
    (List.replicate a.v.x (rootX y z))
  refine q.reorder ?_ ?_ <;> apply List.perm_iff_count.mpr <;> intro j <;>
    simp only [pool,Turn.middle,mid,Turn.firstY,Turn.firstZ,swaps,counts,ite_true,
      combine_replicates,List.count_append] <;> omega

theorem move_y (d : Dots) (hx : x+1 = a.step.after) (hy : y+z+1 = a.step.after)
    (e : a.chooseY = true) :
    Paired K a.v.total n k 4 d ((d.doPair a.secondX n k).doPair a.secondOther n k)
      (pool a.middle x (y+a.step.h) z) (pool a.next x y z) := by
  have u := second_amount ok
  have rx : Ready a.v.total n a.secondX z y x := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step false * a.step.h = _; omega⟩
  have rz : Ready a.v.total n a.secondOther x y z := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step false * a.step.h = _; omega⟩
  have q := ((rx.secondXY pts d rfl).add (rz.secondZY pts _ rfl)).more
    (List.replicate a.middle.y (rootY x z))
  refine q.reorder ?_ ?_ <;> apply List.perm_iff_count.mpr <;> intro j <;>
    simp only [pool,Turn.next,finish,Turn.secondX,Turn.secondOther,Turn.earners,active,
      swaps,counts,e,ite_true,Bool.false_eq_true,ite_false,combine_replicates,List.count_append] <;>
    omega

theorem move_z (d : Dots) (hx : x+1 = a.step.after) (hy : y+z+1 = a.step.after)
    (e : a.chooseY = false) :
    Paired K a.v.total n k 4 d ((d.doPair a.secondX n k).doPair a.secondOther n k)
      (pool a.middle x y (z+a.step.h)) (pool a.next x y z) := by
  have u := second_amount ok
  have rx : Ready a.v.total n a.secondX y z x := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step false * a.step.h = _; omega⟩
  have ry : Ready a.v.total n a.secondOther x z y := ⟨ok,(Turn.sizes ok _
    (by simp [Turn.all,Turn.width])).2,hi,by change mult a.step false * a.step.h = _; omega⟩
  have q := ((rx.secondXZ pts d rfl).add (ry.secondYZ pts _ rfl)).more
    (List.replicate a.middle.z (rootZ x y))
  refine q.reorder ?_ ?_ <;> apply List.perm_iff_count.mpr <;> intro j <;>
    simp only [pool,Turn.next,finish,Turn.secondX,Turn.secondOther,Turn.earners,active,
      swaps,counts,e,Bool.false_eq_true,ite_false,combine_replicates,List.count_append] <;>
    omega

def giveY (a : Turn) := if a.chooseY then a.step.h else 0
def giveZ (a : Turn) := if a.chooseY then 0 else a.step.h

theorem perform_turn (d : Dots) (hx : x+1 = a.step.after) (hy : y+z+1 = a.step.after) :
    Paired K a.v.total n k 8 d (d.doAll a.jobs n k)
      (pool a.v (x+a.step.h) (y+giveY a) (z+giveZ a)) (pool a.next x y z) := by
  have t := (Pair.moves ok).1
  cases e : a.chooseY with
  | true =>
    simp only [giveY,giveZ,e,ite_true,Nat.add_zero]
    exact (first_move pts ok hi d hx (by omega : (y+a.step.h)+z+1 = _)).trans
      (move_y pts ok hi _ hx hy e)
  | false =>
    simp only [giveY,giveZ,e,Bool.false_eq_true,ite_false,Nat.add_zero]
    exact (first_move pts ok hi d hx (by omega : y+(z+a.step.h)+1 = _)).trans
      (move_z pts ok hi _ hx hy e)

end ThinMatmul.MultiState
