import StraightCombine

namespace ThinMatmul.Straight
open FiniteFormula (grid grid_nd)
open ScanCircuit (sumOn)

variable {a b c d e f i j k : Nat}

theorem precise (a b c : Nat) :
    ∃ P : MM a b c, P.Correct ∧ P.products = a*c*b ∧ P.x.gates.length = 0 ∧
      P.y.gates.length = 0 ∧ P.z.gates.length ≤ a*c*b := by
  let s := (grid a c).pair (Schedule.fin b)
  let x : Add (Grid a b) (Grid a c × Fin b) := ⟨[],fun t => some (.inl (t.1.1,t.2))⟩
  let y : Add (Grid b c) (Grid a c × Fin b) := ⟨[],fun t => some (.inl (t.2,t.1.2))⟩
  let z := fun v : Input (Grid a c × Fin b) => fun o : Grid a c =>
    sumOn (List.finRange b) (fun i => v (o,i))
  have hz : Can ((grid a c).size*b) z := by
    intro A r v ho h
    have t := Spent.each (r:=r) (n:=b) (grid a c).entries
      (fun o u => u (fun i => z (v i) o)) (fun _ _ _ up val => up val)
      (fun o _ _ up => (Spent.total (List.finRange b) (fun i j => v i (o,j)) (up ho)
        (fun _ _ => up (h _))).relax (Nat.le_of_eq List.length_finRange))
    exact t.post (fun _ _ q i => q i ((grid a c).covers _))
  obtain ⟨Z,hZ,eq⟩ := Can.compile hz
  refine ⟨⟨_,s,Dense.distinct_pair _ _ grid_nd (List.nodup_finRange _),x,y,Z⟩,?_,
    by simp [Bilinear.products,s],rfl,rfl,by rwa [size_grid] at hZ⟩
  intro X Y o
  change Z.eval _ _ = _
  rw [eq]
  rfl

theorem Bilinear.tile {P : MM d e f} (ok : P.Correct)
    (hd : 0<d) (hf : 0<f) (rows : i ≤ a*d) (inner : j ≤ b*e) (cols : k ≤ c*f) :
    ∃ Q : MM i j k, Q.Correct ∧ Q.products = (a*c*b)*P.products ∧
      Q.work ≤ (a*c*b)*(P.work + d*f) := by
  obtain ⟨R,h,e₁,e₂,e₃,w⟩ := precise a b c
  obtain ⟨M,valid,m,cost⟩ := tensor h ok hd hf
  obtain ⟨Q,v,q,t⟩ := crop valid rows inner cols
  rw [e₁] at m cost
  rw [e₂,e₃,Nat.mul_zero,Nat.mul_zero,Nat.zero_add] at cost
  refine ⟨Q,v,q.trans m,Nat.le_trans (Nat.le_trans t cost) ?_⟩
  rw [Nat.mul_comm _ R.z.gates.length,Nat.add_comm,Nat.left_distrib]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ w) _

theorem Bilinear.flip {P : MM a b c} (ok : P.Correct) :
    ∃ Q : MM c b a, Q.Correct ∧ Q.products = P.products ∧ Q.work ≤ P.work := by
  have X := P.y.can.route Prod.swap id
  have Y := P.x.can.route Prod.swap id
  have Z := P.z.can.route id Prod.swap
  obtain ⟨Q,h,q,w⟩ := package P.wires P.nd _ _ _ X Y Z (by
    intro x y o
    refine Eq.trans ?_ ((ok (y ∘ Prod.swap) (x ∘ Prod.swap) o.swap).trans ?_)
    · change P.z.eval _ _ = _
      apply congrArg (fun t => P.z.eval t o.swap)
      funext i
      exact Int.mul_comm _ _
    exact Panel.total_congr _ (fun _ _ => Int.mul_comm _ _))
  rw [Nat.add_comm P.y.gates.length] at w
  exact ⟨Q,h,q,w⟩

end ThinMatmul.Straight
