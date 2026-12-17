import TiltProgram

/-! Compact intervals admit a common finite search over the three
aspect grids. The real labels affect only the correctness proof. -/
set_option autoImplicit false
set_option maxHeartbeats 315000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}


noncomputable def slack (L : ℕ) := Flat.Tilt.cost L + 6

theorem slack_one (L : ℕ) : 1 ≤ slack L := by
  have low : 6*(L:ℝ)+4 ≤ Flat.Tilt.cost L := le_max_left ..
  unfold slack
  linarith [Nat.cast_nonneg (α:=ℝ) L]

theorem within (i : Flat.Aspect n t) :
    0 ≤ Grid.point n i.val ∧ Grid.point n i.val ≤ 1 := by
  have h : (i.val.val:ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ i.val.isLt)
  unfold Grid.point
  exact ⟨by positivity,div_le_one_of_le₀ h (by positivity)⟩

theorem grid_mem (f : Flat.Aspect n t → Flat.Aspect u t → Flat.Aspect v t → Runtime 3)
    (i : Flat.Aspect n t) (j : Flat.Aspect u t) (k : Flat.Aspect v t) :
    f i j k ∈ cross (Flat.aspectList n t) (cross (Flat.aspectList u t) (Flat.aspectList v t) Prod.mk)
      (fun i z => f i z.1 z.2) :=
  mem_cross (fun i (z : Flat.Aspect u t × Flat.Aspect v t) => f i z.1 z.2)
    (Flat.aspect_hit _ i.property) (mem_cross Prod.mk (Flat.aspect_hit _ j.property)
      (Flat.aspect_hit _ k.property))

theorem execute_mem (g : Stations n u v t L) (hm : M^2 ≤ n) (i : Flat.Aspect n t)
    (j : Flat.Aspect u t) (k : Flat.Aspect v t) :
    run (g.firstTable i M hm) (extend (g.middle.plainReader g.large j)
      (extend (g.bottom.plainReader g.large k) empty)) ∈ g.programs M hm := by
  have mem := grid_mem (g.execute M hm) i j k
  -- First express the checked lookup as an equality before specializing the list.
  have eq : g.execute M hm i j k = run (g.firstTable i M hm)
      (extend (g.middle.plainReader g.large j)
        (extend (g.bottom.plainReader g.large k) empty)) := by
    unfold Stations.execute
    rw [outer_eq,plain_eq,plain_eq]
  exact Eq.mp (congrArg (fun f => f ∈ g.programs M hm) eq) mem

theorem empty_run : (Book.stop (L:=L) (ρ:=ρ) (A:=A)).run = empty := by
  funext a b xs
  rw [Book.run]
  rfl

theorem reposition {i : Fin (n+1)} {j : Fin (u+1)} {k : Fin (v+1)}
    (p : Lookup n M L (Grid.point n i) A) (r : Reader u L (Grid.point u j) C)
    (s : Reader v L (Grid.point v k) C) (hn : 0<n) (hu : 0<u) (hv : 0<v)
    (hm : M^2 ≤ n) (low : 0 ≤ ρ) (high : ρ ≤ 1)
    (f : |Grid.point n i - ρ| ≤ 1/n) (q : |Grid.point u j - ρ| ≤ 1/u)
    (z : |Grid.point v k - ρ| ≤ 1/v)
    (j₀ : 0 ≤ Grid.point u j ∧ Grid.point u j ≤ 1)
    (k₀ : 0 ≤ Grid.point v k ∧ Grid.point v k ≤ 1)
    (price : A+6 ≤ H) (full : C+2 ≤ H)
    (l : List (Runtime 3)) (mem : run p (extend r (extend s empty)) ∈ l) :
    ∃ (p : Lookup n M L ρ H) (r : Reader u L ρ H) (s : Reader v L ρ H),
      run p (Book.more u r (.more v s .stop)).run ∈ l := by
  refine ⟨adjust p hn hm low high f price,
    Reader.adjust r hu q low high j₀.1 j₀.2 full,
    Reader.adjust s hv z low high k₀.1 k₀.2 full,?_⟩
  rw [run_shift p hn hm low high f price,
    ← extend_more r hu q low high j₀.1 j₀.2 full,
    ← extend_more s hv z low high k₀.1 k₀.2 full,empty_run]
  exact mem

theorem Stations.covers (g : Stations n u v t L) (ht : 2 ≤ t)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ)) (M : ℕ) (hm : M^2 ≤ n) :
    ∃ (p : Lookup n M L ρ (slack L)) (r : Reader u L ρ (slack L))
      (s : Reader v L ρ (slack L)),
      run p (Book.more u r (.more v s .stop)).run ∈ g.programs M hm := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) g.base.large
  have hu : 0 < u := Nat.lt_of_lt_of_le (by decide) g.middle.large
  have hv : 0 < v := Nat.lt_of_lt_of_le (by decide) g.bottom.large
  have low : 0 ≤ ρ := le_trans (by positivity) lo
  have high : ρ ≤ 1 := hi.trans (sub_le_self _ (by positivity))
  have full : catalogCost L (Flat.scaleCost L)+2 ≤ slack L :=
    add_le_add (Flat.Tilt.ordinary L) (by norm_num)
  obtain ⟨i,f⟩ := Flat.Mesh.close g.base ht lo hi
  obtain ⟨j,q⟩ := Flat.Mesh.close g.middle ht lo hi
  obtain ⟨k,z⟩ := Flat.Mesh.close g.bottom ht lo hi
  let p := g.firstTable i M hm
  let r := g.middle.plainReader g.large j
  let s := g.bottom.plainReader g.large k
  exact reposition p r s hn hu hv hm low high f q z (within j) (within k) le_rfl full
    _ (execute_mem g hm i j k)

end ThinMatmul.Cascade.Compile.Guarded.First
