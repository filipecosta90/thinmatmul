import TiltMeshOrders
import StraightLayersCode
import StraightTotal

/-! Explicit Bézout merge, coordinate expansion and emission of a simultaneous
signed circuit for arbitrary asymmetric schedules. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Scale
open SmoothOrders SingleRun IntegralPlain IntegralList GroupedCopies ShortListScale
open Population (ell ell_lower ell_pos)
open GroupedRect.Combine (Batch)
namespace Engine
variable {n I x y k C d : ℕ} {gs : Lists}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

variable {B : Budget}

def emit (m : choices n → ℕ) (S : ∀ j, Source B I x y k (m j))
    (b : ∀ j, Batch (S j).list 1 1) : Straight.Sim I x y k :=
  Straight.simultaneousCode (merge (pieces m S)) (plain m S b)

theorem emit_exact (m : choices n → ℕ) (S : ∀ j, Source B I x y k (m j))
    (b : ∀ j, Batch (S j).list 1 1)
    (size : ∀ j, 0 < m j ∧ m j ≤ dim n)
    (one : ∑ j, ((m j ^ (S j).exponent : ℕ):ℤ)*weights m S j = 1)
    (small : ∀ j, (weights m S j).natAbs ≤ 2^bezoutBits n B)
    (good : ∀ j, (S j).Good (b j)) :
    let P := emit m S b
    let a := (choices n).card
    P.SimCorrect ∧ P.products ≤ a*(B.products*(dim n*dim n)) ∧
      P.work ≤ (2*(B.leftBits+dim n)+2) * (a * firstCost n B 1 1 + (a+1)*(I*(x*y))) +
      (2*(B.rightBits+dim n)+2) * (a * rightCost n B + (a+1)*(I*(y*k))) +
      a*(B.products*(dim n*dim n)) +
      (2*decodeBits n B+2) * (a * decodeCost n B I x k + a*(4*(I*(x*k)))) := by
  intro P a
  have ok := compile _ S size (weights m S) one small
  obtain ⟨left,right,out,l,r,t⟩ :=
    Source.fuse_spec m S (weights m S) b (indices n) size small good
  have num : (indices n).length = a := by simp [indices,a]
  rw [num,one_mul,one_mul] at l
  rw [num] at r t
  obtain ⟨exact₁,cost₁,cost₂⟩ := Straight.simultaneousCode_spec (merge (pieces m S))
    ok.exact_list (plain m S b) left right out
  exact ⟨exact₁,cost₁.le.trans ok.terms,cost₂.le.trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l r) ok.terms) t)⟩

abbrev allowed (C n d : ℕ) :=
  budget (resources C n d) (resources C n d * expense d^5) (n^29) (expense d)

theorem emit_work (hn : 513 ≤ n) (hd : Φ n ≤ d) (groups : Brief n gs)
    (S : ∀ j, Source (allowed C n d) I x y k (moduli n gs j))
    (b : ∀ j, Batch (S j).list 1 1)
    (good : ∀ j, (S j).Good (b j))
    (xy : I*(x*y) ≤ resources C n d) (yk : I*(y*k) ≤ resources C n d)
    (xk : I*(x*k) ≤ resources C n d) :
    let P := emit (moduli n gs) S b
    P.SimCorrect ∧ P.work ≤ resources C n d * expense d^20 := by
  obtain ⟨spec,size,weight⟩ := orders hn groups
  obtain ⟨one,small⟩ := weight _ _ (fun j => (S j).power)
  obtain ⟨eq,_,w⟩ := emit_exact (moduli n gs) S b (fun j => ⟨(spec j).1,size j⟩) one small good
  obtain ⟨big,count,dim₀,ln,el,cb⟩ := room_cost hn hd
  let R := resources C n d
  let T := expense d
  let B := allowed C n d
  have z : decodeBits n B ≤ 28*T+2*(T*T) := by
    change max (n^29+dim n) (28*Population.ell n + 2*(commonBits n*T)) ≤ _
    have h : n^29 + dim n ≤ T+T := Nat.add_le_add ln dim₀
    exact max_le (by omega) (Nat.add_le_add (Nat.mul_le_mul_left _ el)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right T cb)))
  refine ⟨eq,w.trans (le_trans ?_ (polynomial_cost (R:=R) big))⟩
  change (2*(n^29+dim n)+2)*((choices n).card*(R*T^5*(10*dim n^2))+
      ((choices n).card+1)*(I*(x*y))) +
    (2*(n^29+dim n)+2)*((choices n).card*(R*T^5*(10*dim n^2))+
      ((choices n).card+1)*(I*(y*k))) +
    (choices n).card*(R*(dim n*dim n)) +
    (2*decodeBits n B+2)*((choices n).card*((R*T^5+R+I*(x*k))*(20*dim n^3))+
      (choices n).card*(4*(I*(x*k)))) ≤ _
  gcongr

end Engine
end ThinMatmul.Aspect.Scale
