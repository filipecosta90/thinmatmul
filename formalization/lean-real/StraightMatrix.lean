import StraightReverse

namespace ThinMatmul.Straight
open Transpose (basis pairing pairing_basis pairing_swap)
open ScanCircuit (sumOn)
open Universal (Biadditive)
open scoped Classical
open FiniteFormula (grid grid_nd)
variable {I J O : Type} {a b c n : Nat}

def multiply : Biadditive Int Int Int :=
  ⟨(· * ·),Int.add_mul,Int.mul_add⟩

theorem Add.matrix [DecidableEq I] (P : Add I O) (s : Schedule I) (nd : s.entries.Nodup)
    (x : Input I) (o : O) : P.eval x o =
      sumOn s.entries (fun i => P.eval (basis i) o * x i) := by
  simp only [Add.eval_int]
  generalize P.formula o = t
  induction t with
  | zero => simp [Form.eval,ScanCircuit.sumOn_zero]
  | read i =>
    simp only [Form.eval]
    have eq : (fun j => basis (K:=Int) j i) = basis i := by
      funext j
      simp [basis,Transpose.put,eq_comm]
    simp only [show ∀ j, basis (K:=Int) j i = basis i j from fun j => congrFun eq j]
    exact (pairing_basis s nd i x).symm
  | add p q hp hq =>
    rw [Form.eval,hp,hq,← ScanCircuit.sumOn_add]
    apply Panel.total_congr
    intro i _
    rw [Form.eval,Int.add_mul]
  | sub p q hp hq =>
    rw [Form.eval,hp,hq,Int.sub_eq_add_neg,← Int.neg_one_mul,
      ← ScanCircuit.sumOn_mul,← ScanCircuit.sumOn_add]
    apply Panel.total_congr
    intro i _
    rw [Form.eval,Int.sub_mul,Int.neg_one_mul,Int.sub_eq_add_neg]

theorem adjoint_basis [DecidableEq I] [DecidableEq O] (s : Schedule O)
    (nd : s.entries.Nodup) (F : Input I → Input O) (o : O) (i : I) :
    adjoint s.entries F (basis o) i = F (basis i) o :=
  (pairing_swap s.entries (F (basis i)) (basis o)).trans (pairing_basis s nd o _)

def prodAt (x : Input (Grid a b)) (y : Input (Grid b c)) (o : Grid a c) :=
  sumOn (List.finRange b) (fun j => x (o.1,j) * y (j,o.2))

theorem prodAt_basis (i : Grid a b) (j : Grid b c) (o : Grid a c) :
    prodAt (basis i) (basis j) o =
      if i.1 = o.1 ∧ i.2 = j.1 ∧ j.2 = o.2 then 1 else 0 := by
  refine Eq.trans ?_ ((Panel.total_delta (List.finRange b) (List.nodup_finRange _) i.2 _
    ).trans (ite_eq_left (List.mem_finRange _)))
  apply Panel.total_congr
  intro k _
  simp only [basis,Transpose.put]
  grind

namespace Bilinear
variable {P : MM a b c}
theorem of_basis (h : ∀ i j o, P.calcZ (basis i) (basis j) o =
    if i.1 = o.1 ∧ i.2 = j.1 ∧ j.2 = o.2 then 1 else 0) : P.Correct := by
  intro x y i
  let p := (List.finRange b).map (fun j => ((i.1,j),(j,i.2)))
  have e : ∀ u v, (P.tree (grid a c)).eval (Universal.unit u) (Universal.unit v) i =
      Universal.intTarget p (Universal.unit u) (Universal.unit v) := by
    intro u v
    change (P.tree (grid a c)).eval (basis u) (basis v) i =
      Universal.intTarget p (basis u) (basis v)
    rw [← int_tree,h,← prodAt_basis]
    simp only [Universal.intTarget,p,List.map_map,Function.comp_def,prodAt,sumOn]
  have val := Universal.transfer multiply (grid a b) (grid b c) _ _ _ e x y
  rw [← eval_tree] at val
  simpa only [multiply,calcZ,eval,Universal.target,p,List.map_map,Function.comp_def] using val

theorem transpose (ok : P.Correct) : ∃ Q : MM a c b, Q.Correct ∧
    Q.products = P.products ∧ Q.work ≤ a*c + 3*P.work := by
  obtain ⟨x,hx,ex⟩ := Can.compile (Can.reverse (F:=P.z.eval) P.z.can (grid a c).entries)
  obtain ⟨z,hz,ez⟩ := Can.compile (Can.reverse (F:=P.x.eval) P.x.can P.wires.entries)
  have hy : Can P.y.gates.length
      (fun v : Input (Grid c b) => P.y.eval (fun i => v i.swap)) :=
    fun _ r v hv h => P.y.can _ r (fun w i => v w i.swap) hv (fun i => h i.swap)
  obtain ⟨y,hy',ey⟩ := Can.compile (F:=fun v : Input (Grid c b) => P.y.eval (fun i => v i.swap)) hy
  let R : MM a c b := ⟨P.W,P.wires,P.nd,x,y,z⟩
  refine ⟨R,of_basis ?_,rfl,?_⟩
  · intro i j o
    have swap : (fun k : Grid b c => basis (K:=Int) j k.swap) = basis j.swap := by
      funext k
      simp only [basis,Transpose.put]
      split <;> split <;> grind
    have val : R.calcZ (basis i) (basis j) o = P.calcZ (basis o) (basis j.swap) i := by
      change z.eval (fun w => x.eval (basis i) w * y.eval (basis j) w) o = _
      simp only [ex,ey,ez,swap,calcZ]
      rw [P.z.matrix P.wires P.nd]
      apply Panel.total_congr
      intro w _
      simp only [adjoint_basis _ grid_nd]
      grind
    rw [val,ok]
    exact (prodAt_basis o j.swap i).trans (by simp only [Prod.fst_swap,Prod.snd_swap]; grind)
  · have size : (grid a c).entries.length = a*c := by
      change (grid a c).size = _
      simp [grid]
    rw [size] at hx
    change z.gates.length ≤ P.products + _ at hz
    change x.gates.length + y.gates.length + P.products + z.gates.length ≤ _
    unfold work
    omega

end Bilinear
end ThinMatmul.Straight
