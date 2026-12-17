import ThinMatmul.ClockPlan

/-! Realizing a scheduled job on arbitrarily interleaved roots.
Undo the orientation on the inactive factors and isolate all active
ones using a permutation, then restore the order on each branch. -/
namespace ThinMatmul.ClockPlan
open MultiState PackedBranch PackedHistory
variable {s : Nat} {j : Job}

def face (w : Batch) (sw : Bool) (x : Shape) :=
  let t := if sw then x.reflect else x
  if w.held = 0 then t else if w.held = 1 then t.turn.turn else t.turn

def localize (w : Batch) (sw : Bool) (x : Shape) :=
  let t := if w.held = 0 then x else if w.held = 1 then x.turn else x.turn.turn
  if sw then t.reflect else t

theorem undo (w : Batch) (sw : Bool) (x : Shape) :
    face w sw (localize w sw x) = x ∧ localize w sw (face w sw x) = x := by
  rcases x with ⟨_,_,_,leg⟩
  cases sw <;> cases leg <;> by_cases a : w.held = 0 <;> by_cases b : w.held = 1 <;>
    simp [face,localize,a,b,Shape.turn,Shape.reflect]

theorem orient_shape (w : Batch) (sw : Bool) (F : Shapes s) :
    global w sw F = face w sw ∘ F := by
  funext i
  cases sw <;> by_cases a : w.held = 0 <;> by_cases b : w.held = 1 <;>
    simp [global,orient,rotate,Config.reflect,Config.turn,face,a,b]

theorem action (j : Job) (rest : List Shape) :
    Act j ((List.ofFn (parent j.batch.s j.a j.b j.r).active).map (face j.batch j.sw) ++ rest)
      ((List.ofFn (child j.a j.b j.c (prototype j.batch)).active).map (face j.batch j.sw) ++ rest) := by
  intro s F m
  let u := face j.batch j.sw
  let v := localize j.batch j.sw
  have uv : u ∘ v = id := funext fun i => (undo _ _ i).1
  have vu : v ∘ u = id := funext fun i => (undo _ _ i).2
  have hf := m.map v
  rw [List.map_append,List.map_map,show v ∘ face j.batch j.sw = id from vu,
    List.map_id,List.map_ofFn] at hf
  obtain ⟨π,e,t⟩ := perm_positions _ _ _ hf
  refine ⟨⟨_,π,(rest.map v).get⟩,?_,?_⟩
  · change F = global _ _ (π.join _ _)
    rw [orient_shape,← e]
    exact funext fun i => (undo _ _ (F i)).1.symm
  · simp only [Layout.finish,Layout.axes,orient_shape]
    have q := (t (child j.a j.b j.c (prototype j.batch)).active).map u
    simp only [List.map_append,List.map_map,List.map_ofFn,uv,List.map_id] at q
    rw [List.map_ofFn]
    exact q

private theorem labels (b : Batch) :
    (List.ofFn (prototype b)).Perm
      (List.replicate (b.s-b.k) 0 ++ List.replicate b.k 3) := by
  obtain ⟨ok,c,d,_⟩ := prototype_spec b
  apply List.perm_iff_count.mpr
  intro x
  by_cases h : x = 0
  · subst x
    simp [c,List.count_replicate]
  by_cases k : x = 3
  · subst x
    simp [d,List.count_replicate]
  have ne : x ∉ List.ofFn (prototype b) := by
    intro e
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp e
    exact (ok i).elim h k
  simp [List.count_eq_zero_of_not_mem ne,List.count_replicate,Ne.symm h,Ne.symm k]

theorem single (b : Batch) (sw : Bool) (p x y z h : Nat)
    (size : (p+1)*h = (y+1)+(z+1)+x) (rest : List Shape) :
    Act ⟨b,sw,p,x,y+1,z+1,h,size⟩
      (List.replicate b.s (face b sw (rootZ x (y+h))) ++ rest)
      (List.replicate (b.s-b.k) (face b sw (rootZ x y)) ++
        List.replicate b.k (face b sw (rootY x z)) ++ rest) := by
  refine Act.reorder (action ⟨b,sw,p,x,y+1,z+1,h,size⟩ rest) ?_ ?_
  · have e : (parent b.s x (y+1) h).active = fun _ => rootZ x (y+h) := by
      funext i
      simp only [parent,Block.active,rootZ,Bool.false_eq_true,ite_false]
      congr 1 <;> omega
    simp [e,← list_of_range,List.map_const']
  · let g := fun i : Fin 4 => if i = 3 then rootY x z else rootZ x y
    have e : (child x (y+1) (z+1) (prototype b)).active = g ∘ prototype b := by
      funext i
      by_cases a : prototype b i = 3 <;>
        simp [child,Block.active,g,rootY,rootZ,Interpolate.sourceLength,Interpolate.targetLength,a] <;>
        omega
    simp only [e,← List.map_ofFn]
    have u := (((labels b).map g).map (face b sw)).append_right rest
    simpa [g] using u.symm

end ThinMatmul.ClockPlan
