import RouteInventory

namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel.Test (Raw)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {j : Job}
  {V : Dots} {P : Type} {I b : ℕ}
  (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)
variable {z : K hm}

def Located (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
    (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)
    (I : ℕ) (i k : Raw s) (z : K hm) :=
  let f := frame a u w p e
  ∀ (x : (config I V a.start).X) (y : (config I (f.leave a h) (a.next h)).X),
    Test.raw x = i → Test.raw y = k → Test.entry f I a h y x = z

theorem send_idle (q : Fin 3) (hq : q ≠ j.batch.held) (x : Fin ((frame a u w p e).entry q)) :
    ((frame a u w p e).openAt.send q x).val = x.val := by
  simp [frame,relabel,hq]
  rfl

theorem send_live (q : Fin 3) (hq : q = j.batch.held) (x : Fin ((frame a u w p e).entry q))
    (z : Input P u w) (hit : x.val = (enter a u w p z).val) :
    ((frame a u w p e).openAt.send q x).val = (e z).val := by
  subst q
  let f := frame a u w p e
  have hx : x = Fin.cast f.entry_eq.symm (enter a u w p z) := Fin.ext hit
  rw [hx]
  exact congrArg Fin.val (frame_tag a u w p e z.1 z.2.1 z.2.2)

theorem whereX (i k : Raw s) (side : j.batch.held = 0)
    (ok : Test.AtRow (frame a u w p e) I a h i k z) :
    Located a u w p e h I i k z := by
  intro x y hx hy
  refine (Test.active _ _ _ _ ok x y ?_ hy).2.2
  intro t ht
  apply Test.raw_inj
  refine Eq.trans ?_ (ht.trans hx.symm)
  exact Prod.ext rfl (Prod.ext (send_idle a u w p e 2 (by omega) _)
    (Prod.ext (send_idle a u w p e 1 (by omega) _) rfl))

theorem whereY (idx c : ℕ) (r : Input P u w) (degs : Fin s → ℕ) (k : Raw s)
    (side : j.batch.held = if j.sw then 1 else 2)
    (ok : Test.AtRow (frame a u w p e) I a h
      (Test.turned j.sw (idx,(enter a u w p r).val,c,degs)) k z) :
    Located a u w p e h I (Test.turned j.sw (idx,(e r).val,c,degs)) k z := by
  intro x y hx hy
  refine (Test.active _ _ _ _ ok x y ?_ hy).2.2
  intro t ht
  apply Test.raw_inj
  refine Eq.trans ?_ hx.symm
  cases hsw : j.sw <;> simp only [hsw,Test.turned,Bool.false_eq_true,ite_false,ite_true,
    Test.reverse,Test.raw,Prod.mk.injEq] at ht side
  · exact Prod.ext ht.1 (Prod.ext (send_live a u w p e 2 side.symm _ r ht.2.1)
      (Prod.ext ((send_idle a u w p e 1 (by omega) _).trans ht.2.2.1) ht.2.2.2))
  · exact Prod.ext ht.1 (Prod.ext ((send_idle a u w p e 2 (by omega) _).trans ht.2.1)
      (Prod.ext (send_live a u w p e 1 side.symm _ r ht.2.2.1) ht.2.2.2))

theorem whereZ (idx c : ℕ) (r : Input P u w) (degs : Fin s → ℕ) (k : Raw s)
    (side : j.batch.held = if j.sw then 2 else 1)
    (ok : Test.AtRow (frame a u w p e) I a h
      (Test.turned j.sw (idx,c,(enter a u w p r).val,degs)) k z) :
    Located a u w p e h I (Test.turned j.sw (idx,c,(e r).val,degs)) k z := by
  intro x y hx hy
  refine (Test.active _ _ _ _ ok x y ?_ hy).2.2
  intro t ht
  apply Test.raw_inj
  refine Eq.trans ?_ hx.symm
  cases hsw : j.sw <;> simp only [hsw,Test.turned,Bool.false_eq_true,ite_false,ite_true,
    Test.reverse,Test.raw,Prod.mk.injEq] at ht side
  · exact Prod.ext ht.1 (Prod.ext ((send_idle a u w p e 2 (by omega) _).trans ht.2.1)
      (Prod.ext (send_live a u w p e 1 side.symm _ r ht.2.2.1) ht.2.2.2))
  · exact Prod.ext ht.1 (Prod.ext (send_live a u w p e 2 side.symm _ r ht.2.1)
      (Prod.ext ((send_idle a u w p e 1 (by omega) _).trans ht.2.2.1) ht.2.2.2))

end
end ThinMatmul.LiveCap.Inventory
