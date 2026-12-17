import SectionThreeKeys
import ThinMatmul.GroupedRectPorts

/-! Section 3. Reindex the joint list network by the entries of a block.
Apply the narrow panel algorithm once for every group of vectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000
namespace ThinMatmul.SectionThree
open GroupedRect GroupedWidth OneGrid FiniteFormula ShortGrouping
noncomputable section
universe u
variable {K : Type u} [Field K] {N a b k u v e m T E W : ℕ} {Q : Type}
  {G : Plan K a b k e Q}

/-- The same positions, first indexed as a batch of arrays, then as a block. -/
def positions (u v : ℕ) (I : Type) : Renaming (Grid (u*v) 1 × I) (Grid u v × I) where
  «to» z := (finProdFinEquiv.symm z.1.1,z.2)
  back z := ((finProdFinEquiv z.1,0),z.2)
  first z := by
    rcases z with ⟨⟨p,i⟩,z⟩
    simp only [Equiv.apply_symm_apply, Subsingleton.elim i (0 : Fin 1)]
  second z := by simp

theorem reshape (C : G.Networks (u*v) 1) :
    ∃ H : G.Networks u v, H.first.cost = C.first.cost ∧
      H.right.cost = C.right.cost ∧ H.decode.cost = C.decode.cost := by
  let f := positions u v (Grid a b)
  let g := positions u v (Grid a b ⊕ Fin e)
  refine ⟨⟨f.rename g C.first,C.right,C.decode,?_,C.right_ok,C.decode_ok⟩,
    f.cost g C.first,rfl,rfl⟩
  intro x i z
  rw [Renaming.eval]
  simp only [f,g,positions,Function.comp_apply,C.first_ok,Equiv.symm_apply_apply]

set_option exponentiation.threshold 262144 in
theorem panels {x y : ℕ} (valid : G.Correct) (ordinary : Ordinary G)
    (hx : 0 < x) (hy : 0 < y) (xa : x ≤ a) (yb : y ≤ b)
    (hT : 0 < T) (hE : 0 < E) (left : x*T ≤ N) (right : y*T ≤ N)
    (eu : u = chunks N x) (ev : v = chunks N y) (width : m ≤ k)
    (extra : (e+1)*T ≤ 4*(x*y)) (terms : G.wires.size ≤ x*y*E)
    (room : (13*E*T)^262144 ≤ min u v)
    (C : G.Networks u v) (first : C.first.cost ≤ u*v*(x*y)*W)
    (vector : C.right.cost + C.decode.cost ≤ x*y*E) :
    ∃ p : BlockProgram K N N m, p.Correct ∧
      p.products*T ≤ N*N*(T+383) ∧ p.work ≤ N*N*(2400000000008+16*W) := by
  classical
  have both : 0 < min u v := lt_of_lt_of_le (by positivity) room
  have rows : N ≤ x*u := eu.symm ▸ (GroupingCost.round_up hx left).1
  have cols : N ≤ y*v := ev.symm ▸ (GroupingCost.round_up hy right).1
  have outer := rows.trans (Nat.mul_le_mul_right _ xa)
  have inner := cols.trans (Nat.mul_le_mul_right _ yb)
  have pad : GroupingCost.Close T 3 (x*y*(u*v)) (N*N) := by
    rw [eu,ev]
    exact GroupingCost.two_sides hx hy hT left right
  let : Nonempty (Grid a b ⊕ Fin e) :=
    ⟨.inl (⟨0,hx.trans_le xa⟩,⟨0,hy.trans_le yb⟩)⟩
  let back := Function.invFun (reading (a:=a) (b:=b) (e:=e) x y)
  let F := regroup G back
  let H := redirect C back
  obtain ⟨l,hl,P,D,good,_,maximal,small,_,pr,work,_⟩ := G.grouping C valid both
  have hu := lt_of_lt_of_le both (min_le_left ..)
  let p : BlockProgram K N N m :=
    ⟨BlockKey x y e,Q,inferInstance,inferInstance,a,b,k,u,v,l,F,H,P,D,hl,hu,
      outer,inner,width⟩
  have ok : p.Correct := by
    intro X Y i j
    let f := fun t : Grid N N => X t.1 t.2
    let g := fun t : Grid N m => Y t.1 t.2
    exact (redirected_crop C ordinary D good hl hu outer width f g (i,j) rows cols back
      (fun _ => Function.apply_invFun_apply)).trans
      (G.crop_correct C D hl hu outer width f g good valid inner (i,j))
  have wide := ShortGrid.root_large room maximal
  have et : E*T ≤ l := le_trans (by rw [Nat.mul_assoc]; omega : E*T ≤ 13*E*T) wide
  have tl : T ≤ l := (Nat.le_mul_of_pos_left T hE).trans et
  have el : E ≤ l := (Nat.le_mul_of_pos_right E hT).trans et
  have paid : G.wires.size*T ≤ x*y*l :=
    (Nat.mul_le_mul_right T terms).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ et)
  have count : (F.panels l).length*l ≤ (x*y+(e+1))*l+G.wires.size :=
    (F.panel_count l).trans (Nat.add_le_add_right (Nat.mul_le_mul_right l (regroup_size G back)) _)
  have price : p.products*l*l ≤ ((x*y+(e+1))*l+G.wires.size)*(u*v*(l+15)) := by
    change F.products P*l*l ≤ _
    rw [Recipe.products,Nat.mul_assoc _ l l,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul count pr
  have vectors := GroupingCost.vectors (B:=x*y) small
    (vector.trans (Nat.mul_le_mul_left _ el))
  let cost := C.first.cost + (v*C.right.cost + u*C.decode.cost)
  have bill : cost ≤ x*y*(u*v)*(2+4*W) := by
    have h := Nat.add_le_add first vectors
    rw [Nat.mul_comm (u*v)] at h
    exact h.trans (by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ (by omega))
  have total : p.work*l ≤ cost*l + ((x*y+(e+1))*l+G.wires.size)*(100000000000*u*v) := by
    change (C.first.cost + v*C.right.cost + (F.panels l).length*D.work + u*C.decode.cost)*l ≤ _
    rw [show C.first.cost + v*C.right.cost + (F.panels l).length * D.work +
      u*C.decode.cost = cost + (F.panels l).length * D.work by unfold cost; omega,
      Nat.add_mul,Nat.mul_right_comm (F.panels l).length]
    exact Nat.add_le_add_left (Nat.mul_le_mul count work) _
  exact ⟨p,ok,ShortGrid.relative hT tl extra paid pad price,
    ShortGrid.work_bound hT tl extra paid pad bill total⟩

end
end ThinMatmul.SectionThree
