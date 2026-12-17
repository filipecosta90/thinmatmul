import RouteLive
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

theorem boundX (side : j.batch.held = 0)
    (t : MultiState.Block j.batch.s) (i : Fin s) :
    (a.axes t i).x = (a.split.join t.active a.rest i).x := by
  cases hs : j.sw <;>
    simp [Layout.axes,PackedBranch.global,PackedBranch.orient,PackedBranch.rotate,side,hs,
      MultiState.Config.reflect,MultiState.Shape.reflect]

theorem indicesX {D : Dots} (side : j.batch.held = 0)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    (x : Fin (D 2)) (y : Fin (D 1)) (r : ℕ) (d : Fin s → ℕ) :
    ∃ (i : Fin (dotU j.batch j.sw (frame a u w p e).entry)) (k : Fin (dotW j.batch j.sw (frame a u w p e).entry)),
    (r,x.val,y.val,d) = Test.turned j.sw
      (r,i.val,k.val,d) := by
  cases hs : j.sw
  · have g : dotU j.batch false (frame a u w p e).entry = D 2 := by
      simpa [dotU,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 2 (by omega)
    have k : dotW j.batch false (frame a u w p e).entry = D 1 := by
      simpa [dotW,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 1 (by omega)
    exact ⟨Fin.cast g.symm x,Fin.cast k.symm y,rfl⟩
  · have g : dotU j.batch true (frame a u w p e).entry = D 1 := by
      simpa [dotU,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 1 (by omega)
    have k : dotW j.batch true (frame a u w p e).entry = D 2 := by
      simpa [dotW,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 2 (by omega)
    exact ⟨Fin.cast g.symm y,Fin.cast k.symm x,rfl⟩

theorem rowsX {D : Dots} (side : j.batch.held = 0)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    (t : MultiState.Block j.batch.s)
    (x : (config I D (a.axes t)).X) (hx : x ∈ Flow.rows I D (a.axes t)) :
    ∃ (d : ∀ i, Fin (t.x i)) (r : Fin I) (k : (rest a u w p e).X),
      k ∈ (rest a u w p e).xs ∧
      Test.raw x = Test.turned j.sw
        (r.val,k.1.val,k.2.1.val,
          a.split.join (fun i => (d i).val) k.2.2) := by
  have len := (a.split.bounds t.active a.rest MultiState.Shape.x x.2.2.2).mp
    (fun i => (MultiState.scheduled.mp hx i).trans_eq (boundX a side t i))
  obtain ⟨i,k,hit⟩ := indicesX a u w p e side same x.2.1 x.2.2.1 x.1.val x.2.2.2
  refine ⟨fun i => ⟨_,len.1 i⟩,x.1,(i,k,a.split.last x.2.2.2),
    MultiState.reader_mem.mpr len.2,?_⟩
  refine hit.trans ?_
  exact congrArg (fun w => Test.turned j.sw (x.1.val,i.val,k.val,w))
    (a.split.join_back _).symm


theorem boundY (side : j.batch.held = if j.sw then 1 else 2)
    (t : MultiState.Block j.batch.s) (i : Fin s) :
    (a.axes t i).x = (a.split.join t.active a.rest i).y := by
  cases hs : j.sw <;> (try simp only [hs,Bool.false_eq_true,ite_false,ite_true] at side) <;>
    simp [Layout.axes,PackedBranch.global,PackedBranch.orient,PackedBranch.rotate,side,hs,
      MultiState.Config.turn,MultiState.Config.reflect,MultiState.Shape.turn,MultiState.Shape.reflect]

theorem indicesY {D : Dots} (side : j.batch.held = if j.sw then 1 else 2)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    {Z : Type} (tag : Z ≃ Fin (D j.batch.held))
    (x : Fin (D 2)) (y : Fin (D 1)) (r : ℕ) (d : Fin s → ℕ) :
    ∃ (z : Z) (i : Fin (dotU j.batch j.sw (frame a u w p e).entry)),
    (r,x.val,y.val,d) = Test.turned j.sw
      (r,(tag z).val,i.val,d) := by
  cases hs : j.sw <;> try simp only [hs,Bool.false_eq_true,ite_false,ite_true] at side
  · let z := tag.symm (Fin.cast (congrArg D side.symm) x)
    have eq : (tag z).val = x.val := congrArg Fin.val (tag.apply_symm_apply _)
    have k : dotU j.batch false (frame a u w p e).entry = D 1 := by
      simpa [dotU,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 1 (by omega)
    refine ⟨z,Fin.cast k.symm y,?_⟩
    rw [eq]
    rfl
  · let z := tag.symm (Fin.cast (congrArg D side.symm) y)
    have eq : (tag z).val = y.val := congrArg Fin.val (tag.apply_symm_apply _)
    have k : dotU j.batch true (frame a u w p e).entry = D 2 := by
      simpa [dotU,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 2 (by omega)
    refine ⟨z,Fin.cast k.symm x,?_⟩
    rw [eq]
    rfl

theorem rowsY {D : Dots} (side : j.batch.held = if j.sw then 1 else 2)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    {Z : Type} (tag : Z ≃ Fin (D j.batch.held))
    (t : MultiState.Block j.batch.s)
    (x : (config I D (a.axes t)).X) (hx : x ∈ Flow.rows I D (a.axes t)) :
    ∃ (z : Z) (d : ∀ i, Fin (t.y i)) (r : Fin I) (k : (rest a u w p e).Y),
      k ∈ (rest a u w p e).ys ∧
      Test.raw x = Test.turned j.sw
        (r.val,(tag z).val,k.1.val,
          a.split.join (fun i => (d i).val) k.2) := by
  have len := (a.split.bounds t.active a.rest MultiState.Shape.y x.2.2.2).mp
    (fun i => (MultiState.scheduled.mp hx i).trans_eq (boundY a side t i))
  obtain ⟨z,i,hit⟩ := indicesY a u w p e side same tag x.2.1 x.2.2.1 x.1.val x.2.2.2
  refine ⟨z,fun i => ⟨_,len.1 i⟩,x.1,(i,a.split.last x.2.2.2),
    MultiState.held_mem.mpr len.2,?_⟩
  refine hit.trans ?_
  exact congrArg (fun w => Test.turned j.sw (x.1.val,(tag z).val,i.val,w))
    (a.split.join_back _).symm


theorem boundZ (side : j.batch.held = if j.sw then 2 else 1)
    (t : MultiState.Block j.batch.s) (i : Fin s) :
    (a.axes t i).x = (a.split.join t.active a.rest i).z := by
  cases hs : j.sw <;> (try simp only [hs,Bool.false_eq_true,ite_false,ite_true] at side) <;>
    simp [Layout.axes,PackedBranch.global,PackedBranch.orient,PackedBranch.rotate,side,hs,
      MultiState.Config.turn,MultiState.Config.reflect,MultiState.Shape.turn,MultiState.Shape.reflect]

theorem indicesZ {D : Dots} (side : j.batch.held = if j.sw then 2 else 1)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    {Z : Type} (tag : Z ≃ Fin (D j.batch.held))
    (x : Fin (D 2)) (y : Fin (D 1)) (r : ℕ) (d : Fin s → ℕ) :
    ∃ (z : Z) (i : Fin (dotW j.batch j.sw (frame a u w p e).entry)),
    (r,x.val,y.val,d) = Test.turned j.sw
      (r,i.val,(tag z).val,d) := by
  cases hs : j.sw <;> try simp only [hs,Bool.false_eq_true,ite_false,ite_true] at side
  · let z := tag.symm (Fin.cast (congrArg D side.symm) y)
    have eq : (tag z).val = y.val := congrArg Fin.val (tag.apply_symm_apply _)
    have k : dotW j.batch false (frame a u w p e).entry = D 2 := by
      simpa [dotW,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 2 (by omega)
    refine ⟨z,Fin.cast k.symm x,?_⟩
    rw [eq]
    rfl
  · let z := tag.symm (Fin.cast (congrArg D side.symm) x)
    have eq : (tag z).val = x.val := congrArg Fin.val (tag.apply_symm_apply _)
    have k : dotW j.batch true (frame a u w p e).entry = D 1 := by
      simpa [dotW,PackedHistory.Batch.left,PackedHistory.Batch.right,side] using same 1 (by omega)
    refine ⟨z,Fin.cast k.symm y,?_⟩
    rw [eq]
    rfl

theorem rowsZ {D : Dots} (side : j.batch.held = if j.sw then 2 else 1)
    (same : ∀ i, i ≠ j.batch.held → (frame a u w p e).entry i = D i)
    {Z : Type} (tag : Z ≃ Fin (D j.batch.held))
    (t : MultiState.Block j.batch.s)
    (x : (config I D (a.axes t)).X) (hx : x ∈ Flow.rows I D (a.axes t)) :
    ∃ (z : Z) (d : ∀ i, Fin (t.z i)) (r : Fin I) (k : (rest a u w p e).Z),
      k ∈ (rest a u w p e).zs ∧
      Test.raw x = Test.turned j.sw
        (r.val,k.1.val,(tag z).val,
          a.split.join (fun i => (d i).val) k.2) := by
  have len := (a.split.bounds t.active a.rest MultiState.Shape.z x.2.2.2).mp
    (fun i => (MultiState.scheduled.mp hx i).trans_eq (boundZ a side t i))
  obtain ⟨z,i,hit⟩ := indicesZ a u w p e side same tag x.2.1 x.2.2.1 x.1.val x.2.2.2
  refine ⟨z,fun i => ⟨_,len.1 i⟩,x.1,(i,a.split.last x.2.2.2),
    MultiState.held_mem.mpr len.2,?_⟩
  refine hit.trans ?_
  exact congrArg (fun w => Test.turned j.sw (x.1.val,i.val,(tag z).val,w))
    (a.split.join_back _).symm


end
end ThinMatmul.LiveCap.Inventory


