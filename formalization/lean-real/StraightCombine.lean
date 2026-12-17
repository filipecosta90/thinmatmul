import StraightTrayCost
import StraightPositive

namespace ThinMatmul.Straight
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch)
open IntegerGates (Plain)
open ScanCost (cutoff)
open scoped Classical

local instance {I x y k : Nat} : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

set_option exponentiation.threshold 300000 in
theorem combine_exact {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) (ok : P.Correct) (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (good : F.multiple id 1) (B : Batch F u v)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (_hy : 0<y) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) :
    ∃ Q : MM N M L, ∃ t>0, t^262144 ≤ min u v ∧ min u v < (t+1)^262144 ∧ Q.Correct ∧
      ∃ groups, groups*t ≤ (P.products*(x*y) + cutoff P.products I * e)*t + cutoff P.products I*r ∧
        Q.products*t ≤ groups*(u*v*(t+15)) ∧
        Q.work ≤ groups*(100000000000*u*v) +
          (u*v*(x*y)*P.x.gates.length + v*(y*k)*P.y.gates.length + u*(x*k)*P.z.gates.length) +
          cutoff P.products I*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  obtain ⟨t,ht,_,lo,up⟩ := Narrow.maximal (U:=min u v) (m:=1) (t:=262144)
    (by decide) (by omega) (by rw [Nat.one_pow];omega)
  obtain ⟨C,test,pr,w⟩ := panel (Nat.le_trans lo (Nat.min_le_left _ _))
    (Nat.le_trans lo (Nat.min_le_right _ _)) ht
  obtain ⟨R,h,c,b,hp',hw'⟩ := Tray.expanded P (place P hp hi) F B hx hk ok good
    first right out hu ht C test
  obtain ⟨Q,hq,eq,n⟩ := Bilinear.crop h rows inner cols
  refine ⟨Q,t,ht,lo,up,hq,c,b,?_,Nat.le_trans (Nat.le_trans n hw') ?_⟩
  · rw [eq,hp',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ pr
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _) _

theorem combine {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) (ok : P.Correct) (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (good : F.multiple id 1) (B : Batch F u v)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (hy : 0<y) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) :
    ∃ Q : MM N M L, ∃ t>0, t^262144 ≤ min u v ∧ min u v < (t+1)^262144 ∧ Q.Correct ∧
      ∃ groups, groups*t ≤ (P.products*(x*y) + cutoff P.products I * e)*t + cutoff P.products I*r ∧
        Q.products*t ≤ groups*(u*v*(t+15)) ∧
        Q.work ≤ groups*(100000000000*u*v) +
          (u*v*(x*y)*P.work + v*(y*k)*P.work + u*(x*k)*P.work) +
          cutoff P.products I*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  obtain ⟨Q,t,ht,lo,up,hq,c,b,pr,w⟩ := combine_exact P ok hp F good B first right out
    hi hx hy hk hu hv rows inner cols
  refine ⟨Q,t,ht,lo,up,hq,c,b,pr,Nat.le_trans w ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (show P.x.gates.length ≤ P.work from by
      unfold Bilinear.work;omega)) (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega)))
    (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega)))) _

end ThinMatmul.Straight
