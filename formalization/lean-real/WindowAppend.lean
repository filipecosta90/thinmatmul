import WindowAllocate
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_cut cut_inj)
open PackedHistory (History Batch)
open PackedBranch (cut)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
variable {m n D C P B d : ℕ} {hm : 0 < m} {l r : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u v : Limit}

open MultiTensor (delta)

def laneId [DecidableEq X] (nd : xs.Nodup) :
    RunsParallel n D C P B s wiring xs xs (l:=[]) (fun _ y x => (delta y x : K hm)) := by
  intro A _ _ _ p _ dst
  let src : Cells (reserved n D) (More p) xs ↪ S := {
    toFun z := dst (z.1,z.2.1.1,z.2.2)
    inj' := by
      rintro ⟨i,⟨j,w⟩,x⟩ ⟨i',⟨j',w'⟩,x'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj (dst.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain rfl : w = w' := Subtype.ext (by cases w.val; cases w'.val; rfl)
      rfl }
  refine ⟨src,Ribbon.wire hm P some,Ribbon.wire_rated _,?_⟩
  intro data i j w v hv x
  change Layer.run (raw (Graded.wire hm n D C P s some).fs) data _ = _
  rw [Graded.wire_eval]
  exact (hv w x).trans ((ite_eq_left rfl).trans
    (MultiTerminal.reverse_pick _ nd _ x.2 v).symm)


open scoped Classical in
private theorem nest {T : Type} [Zero T] (e : X ≃ Y × Z) (x : X) (y : Y) (z : Z) (v : T) :
    one x (e.symm (y,z)) v = one (e x).2 z (one (e x).1 y v) := by
  simp only [one,e.eq_symm_apply,Prod.ext_iff]
  by_cases h : (e x).2 = z <;> simp [h]

set_option maxHeartbeats 900000 in
@[macro_inline] def RunsParallel.append [DecidableEq X] [DecidableEq Y] {F : History l → Y → X → K hm} {G : History r → Z → Y → K hm}
    (hf : RunsParallel n D C P B s u xs ys F) (hg : RunsParallel n D C P B s v ys zs G)
    (space : Room l xs ys) :
    RunsParallel n D C P B s (u+v) xs zs (l:=l++r) (fun w z x =>
      total ys (fun y => G (cut r l w).2 z y * F (cut r l w).1 y x)) := by
  intro A _ sa nd p room dst
  let head := first (l:=l) (r:=r) p
  let tail := last (l:=l) (r:=r) p
  let a := hf A sa nd head room dst
  let mid := a.1
  let f := a.2.val
  have runF := a.2.property.2
  let b := hg (More head) (collect (more head sa)) (collect_nd _) tail
    (liftRooms space head room) mid
  let src := b.1
  let g := b.2.val
  have runG := b.2.property.2
  refine ⟨regroup p src,f.seq g,a.2.property.1.seq b.2.property.1,?_⟩
  intro data i j w v hv x
  let e := split (a:=0) (l:=l) (r:=r) (p j)
  let k := e w
  rw [show raw (f.seq g).fs = raw g.fs ++ raw f.fs from List.map_append,Layer.run_append]
  let values := fun y => total zs (fun z => v z * G k.2.val z y)
  have intermediate : ∀ (t : Selected 0 (head j)) y,
      Layer.run (raw g.fs) data (mid (i,⟨j,t⟩,y)) =
        one k.1 t (values y.val) := by
    intro t y
    let u := fun z => one k.1 t (v z)
    have hdata : ∀ (q : Selected 0 (tail ⟨j,t⟩)) z,
        data (src (i,⟨⟨j,t⟩,q⟩,z)) = one k.2 q (u z.val) := by
      intro q z
      rw [← regroup_at (l:=l) (r:=r) p src i j z t q,hv]
      exact nest e w t q (v z.val)
    rw [runG _ i ⟨j,t⟩ k.2 u hdata y]
    by_cases h : k.1 = t
    · simp only [u,one,ite_eq_left h,values]
    · simp only [u,one,ite_eq_right h,Lean.Grind.Semiring.zero_mul,Panel.total_zero]
  rw [runF _ i j k.1 values intermediate x]
  refine Eq.trans ?_ ((Panel.exchange ys zs (fun y z =>
    v z * (G k.2.val z y * F k.1.val y x.val))).trans ?_)
  · apply total_congr
    intro y _
    unfold values
    rw [Panel.through_total _ _ (· * F k.1.val y x.val)
      (fun _ _ => Lean.Grind.Semiring.right_distrib ..)]
    exact total_congr _ (fun _ _ => Lean.Grind.Semiring.mul_assoc ..)
  · apply total_congr
    intro z _
    exact (Panel.through_total _ _ (v z * ·) (Lean.Grind.Semiring.left_distrib _)).symm



end ThinMatmul.ChainRows.Prefix
