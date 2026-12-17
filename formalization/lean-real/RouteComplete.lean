import RouteLower

namespace ThinMatmul.LiveCap.Inventory

open PackedBranch (Job)
open PackedBranch.Parallel ReaderSwap ReaderResidue
open scoped Classical
noncomputable section
universe u
variable {R : Type u} [Lean.Grind.CommRing R] {j : Job}
  {N m W : ℕ} {q : Bool} {D : Digits N m} {k : Fin m} {T : D.Labels → Shape N}


variable (f : Rounds D k T) (c : Safe D k) (b l : D.Labels)
    (eb : f.select b = some c.toChoice) (el : f.select l = some c.toChoice)
    (i : (c.base.orient c.other).Point) (t : (c.child q).Point)

def original (e : f.select b = some c.toChoice) (i : (c.base.orient c.other).Point) :
    Fiber.Space T :=
  ⟨b,(f.prior b _ e).put ((c.base.axes c.other).run i)⟩

theorem tail (gone : rounded (D.second k) (D.n k) c.toChoice.activeSize ≤ i.1.val) :
    (f.split R).map (Layer.delta (later f c l el t)) (original f c b eb i) = 0 := by
  have out : rounded (D.second k) (D.n k) c.toChoice.activeSize ≤
      c.toChoice.axis ((c.base.axes c.other).run i) := by
    rw [Choice.axis,(c.base.axes c.other).left]
    exact gone
  rw [original,f.tail _ b _ eb _ out]
  apply ite_eq_right
  intro eq
  have same : b = l := congrArg Sigma.fst eq
  subst l
  have hit := (f.prior b _ eb).put_inj _ _ (eq_of_heq (Sigma.mk.inj eq).2)
  have none := c.tail_inactive q _ out
  rw [hit,(c.chart q).left] at none
  contradiction

def kept (c : Safe D k) (b l : D.Labels)
    (i : (c.base.orient c.other).Point) (t : (c.child q).Point) :=
  (∀ v, v ≠ k → l v = b v) ∧ t.2.1.val = i.2.1.val

theorem trimY (u : Method R j) (y : NextY u W q) (x : PrevY u W)
    (gone : rounded u.second u.n W ≤ x.2.2.val) :
    kernelY u W q y x = 0 := by
  obtain ⟨x,z⟩ := x
  rw [kernelY,Split.routed,Split.wired_right]
  exact column_tail _ _ _ _ _ _ _ _ gone

theorem completeY (u : Method R j)
    (hs : D.second k = false) (hr : 0 < j.r)
    (count : p false (D.n k) = j.p+1)
    (size : j.b = D.n k*j.r)
    (canon : u = Method.first _ (D.pos k) hr count size)
    (eq : j.r = c.toChoice.active.site.h) (wid : W = c.toChoice.activeSize)
    (rank : (l k).1 = q) (y : NextY u W q) (x : PrevY u W)
    (post : newCode q y = record (D:=D) k l t)
    (pre : oldCode x = record (D:=D) k b i) :
    (f.split R).map (Layer.delta (later f c l el t)) (original f c b eb i) =
      if kept c b l i t then kernelY u W q y x else 0 := by
  by_cases shared : ∀ v, v ≠ k → l v = b v
  · by_cases cut : i.1.val < rounded (D.second k) (D.n k) c.toChoice.activeSize
    · let i' : c.toChoice.active.shape.Point := (⟨i.1.val,cut⟩,i.2)
      have inside : original f c b eb i = earlier f c b eb i' := rfl
      rw [inside,lowerY f c b l eb el i' t u hs hr count size canon eq wid shared rank y x post pre]
      by_cases same : t.2.1.val = i'.2.1.val
      · exact (ite_eq_left same).trans
          (ite_eq_left (show kept c b l i t from ⟨shared,same⟩)).symm
      · exact (ite_eq_right same).trans
          (ite_eq_right (show ¬kept c b l i t from fun h => same h.2)).symm
    have gone := Nat.le_of_not_gt cut
    have out : rounded u.second u.n W ≤ x.2.2.val := by
      have hit : x.2.2.val = i.1.val := congrArg (fun z => z.2.2.2) pre
      rw [hit,wid]
      subst u
      rw [hs] at gone
      exact gone
    rw [tail f c b l eb el i t gone,trimY u y x out,ite_self]
  · rw [ite_eq_right (show ¬kept c b l i t from fun h => shared h.1)]
    exact Classical.byContradiction fun nz =>
      shared (f.fiber.routed (original f c b eb i) (later f c l el t) nz).1


theorem trimZ (u : Method R j) (y : NextZ u W q) (x : PrevZ u W)
    (gone : rounded u.second u.n W ≤ x.2.2.val) :
    kernelZ u W q y x = 0 := by
  obtain ⟨x,z⟩ := x
  rw [kernelZ,Split.routed,Split.wired_out]
  exact column_tail _ _ _ _ _ _ _ _ gone

theorem completeZ (u : Method R j)
    (hs : D.second k = true) (hr : 0 < j.r)
    (count : p true (D.n k) = j.p+1)
    (size : j.c = D.n k*j.r)
    (canon : u = Method.last _ (D.pos k) hr count size)
    (eq : j.r = c.toChoice.active.site.h) (wid : W = c.toChoice.activeSize)
    (rank : (l k).1 = q) (y : NextZ u W q) (x : PrevZ u W)
    (post : newCode q y = record (D:=D) k l t)
    (pre : oldCode x = record (D:=D) k b i) :
    (f.split R).map (Layer.delta (later f c l el t)) (original f c b eb i) =
      if kept c b l i t then kernelZ u W q y x else 0 := by
  by_cases shared : ∀ v, v ≠ k → l v = b v
  · by_cases cut : i.1.val < rounded (D.second k) (D.n k) c.toChoice.activeSize
    · let i' : c.toChoice.active.shape.Point := (⟨i.1.val,cut⟩,i.2)
      have inside : original f c b eb i = earlier f c b eb i' := rfl
      rw [inside,lowerZ f c b l eb el i' t u hs hr count size canon eq wid shared rank y x post pre]
      by_cases same : t.2.1.val = i'.2.1.val
      · exact (ite_eq_left same).trans
          (ite_eq_left (show kept c b l i t from ⟨shared,same⟩)).symm
      · exact (ite_eq_right same).trans
          (ite_eq_right (show ¬kept c b l i t from fun h => same h.2)).symm
    have gone := Nat.le_of_not_gt cut
    have out : rounded u.second u.n W ≤ x.2.2.val := by
      have hit : x.2.2.val = i.1.val := congrArg (fun z => z.2.2.2) pre
      rw [hit,wid]
      subst u
      rw [hs] at gone
      exact gone
    rw [tail f c b l eb el i t gone,trimZ u y x out,ite_self]
  · rw [ite_eq_right (show ¬kept c b l i t from fun h => shared h.1)]
    exact Classical.byContradiction fun nz =>
      shared (f.fiber.routed (original f c b eb i) (later f c l el t) nz).1

end
end ThinMatmul.LiveCap.Inventory
