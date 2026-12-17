import MeshMeter
import TiltDirectJoint

/-! Bézout extraction from the simultaneous layers. Each order is
read once. The second field counts the actual factors used to clear
all three legs; the third is the number of layers traversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.JointTable
open SmoothOrders IntegralPlain Scale ShortListScale
variable {n d C A : ℕ} {s : Size}

def power (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => power x e * x

theorem power_eq (x e : ℕ) : power x e = x^e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [power,ih,pow_succ]

abbrev Cell := ℕ × ℕ × ℕ

def run (l : List Cell) : List ℤ × ℕ :=
  let xs := l.map (fun r => power r.1 r.2.1)
  let j := BudgetTransfer.Flat.Joint.backward xs
  (BudgetTransfer.Flat.Joint.shrink xs j.2.1,
    (l.map (fun r => r.2.2)).sum + (l.map (fun r => r.2.1)).sum +
      4*j.2.2 + (2*l.length^2 + 10*l.length))

def table (m e k : choices n → ℕ) :=
  (indices n).map (fun i => (m i,e i,k i))

def cost (m e k : choices n → ℕ) :=
  (∑ i, k i) + (∑ i, e i) +
  4*Select.divisions (fun i => m i ^ e i) (indices n) +
  (2*(choices n).card^2 + 10*(choices n).card)

theorem exact (m e k : choices n → ℕ) :
    run (table m e k) = ((indices n).map (Select.coefficients m e), cost m e k) := by
  have nd : (indices n).Nodup := Finset.sort_nodup _ _
  have sum (f : choices n → ℕ) : ((indices n).map f).sum = ∑ i, f i := by
    rw [←List.sum_toFinset f nd]
    simp [indices]
  simp only [run,table,List.map_map,Function.comp_def,power_eq,List.length_map]
  rw [BudgetTransfer.Flat.Joint.back _ _ nd,BudgetTransfer.Flat.Joint.reduce,
      sum k,sum e,show (indices n).length=(choices n).card by simp [indices]]
  rfl

end ThinMatmul.Aspect.Mesh.JointTable
