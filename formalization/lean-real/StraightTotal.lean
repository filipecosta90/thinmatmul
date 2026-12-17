import StraightTotalCost
import StraightLayers
import StraightSimultaneous

/-! Collapse the three integer networks to one simultaneous signed circuit. -/
namespace ThinMatmul.Aspect.Scale
open IntegralPlain SmoothOrders ShortListScale IntegralList GroupedCopies
noncomputable section
variable {I x y k n d C : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

set_option maxHeartbeats 900000 in
theorem total_work {ps : List (Piece (Target I x y k))}
    (hn : 513 ≤ n) (hd : Φ n ≤ d)
    (ok : Compiled n (budget (resources C n d) (resources C n d * expense d^5) (n^29)
      (expense d)) ps)
    (xy : I*(x*y) ≤ resources C n d) (yk : I*(y*k) ≤ resources C n d)
    (xk : I*(x*k) ≤ resources C n d) :
    ∃ P : Straight.Sim I x y k, P.SimCorrect ∧
      (P.work:ℝ) ≤ (2:ℝ)^(2*n*(d:ℝ)+outer C n d+(3*(C:ℝ)+100000)*d) := by
  obtain ⟨big,count,dim₀,ln,el,cb⟩ := room_cost hn hd
  let R := resources C n d
  let S := expense d
  let B := budget R (R*S^5) (n^29) S
  have z : decodeBits n B ≤ 28*S+2*(S*S) := by
    change max (n^29+dim n) (28*Population.ell n + 2*(commonBits n*S)) ≤ _
    have h : n^29 + dim n ≤ S+S := Nat.add_le_add ln dim₀
    exact max_le (by omega) (Nat.add_le_add (Nat.mul_le_mul_left _ el)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right S cb)))
  obtain ⟨A,a,b,c,l,r,t⟩ := ok.networks 1 1 ⟨rfl,rfl⟩
  obtain ⟨P,good,_,w⟩ := Straight.simultaneous (merge ps) ok.exact_list A a b c
  refine ⟨P,good,le_trans ?_ (resources_bound n d C)⟩
  apply (Nat.cast_le (α:=ℝ)).mpr
  refine w.trans (le_trans ?_ (polynomial_cost (R:=R) big))
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (l.trans ?_) (r.trans ?_))
    (ok.terms.trans ?_)) (t.trans ?_)
  · change (2*(n^29+dim n)+2)*((choices n).card*(R*S^5*(10*dim n^2))+
      ((choices n).card+1)*(1*1*(I*(x*y)))) ≤ _
    rw [one_mul,one_mul]
    gcongr
  · change (2*(n^29+dim n)+2)*((choices n).card*(R*S^5*(10*dim n^2))+
      ((choices n).card+1)*(I*(y*k))) ≤ _
    gcongr
  · change (choices n).card*(R*(dim n*dim n)) ≤ _
    gcongr
  · change (2*decodeBits n B+2)*((choices n).card*((R*S^5+R+I*(x*k))*(20*dim n^3))+
      (choices n).card*(4*(I*(x*k)))) ≤ _
    gcongr
end
end ThinMatmul.Aspect.Scale
