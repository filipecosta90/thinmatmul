import Mathlib.Data.Nat.Find
import StraightAssemble
import StraightNarrow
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


def combineCode {N M L a b c I x y k r e u v t : Nat}
    (P : MM a b c) [DecidableEq P.W] (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k)
    (ht : 0<t) (C : MM u v t) : MM N M L :=
  (Tray.expandedCode P (arrange P hp hi) F B hx hk hu ht C).cropCode rows inner cols

set_option maxHeartbeats 600000 in
theorem combineCode_spec {N M L a b c I x y k r e u v t : Nat}
    (P : MM a b c) [DecidableEq P.W] (ok : P.Correct) (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (good : F.multiple id 1) (B : Batch F u v)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k)
    (ht : 0<t) (C : MM u v t) (test : C.Correct)
    (pr : C.products*t ≤ u*v*(t+15)) (w : C.work ≤ 100000000000*u*v) :
    let Q := combineCode P hp F B hi hx hk hu rows inner cols ht C
    Q.Correct ∧
      ∃ groups, groups*t ≤ (P.products*(x*y) + cutoff P.products I * e)*t + cutoff P.products I*r ∧
        Q.products*t ≤ groups*(u*v*(t+15)) ∧
        Q.work ≤ groups*(100000000000*u*v) +
          (u*v*(x*y)*P.x.gates.length + v*(y*k)*P.y.gates.length + u*(x*k)*P.z.gates.length) +
          cutoff P.products I*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  obtain ⟨h,c,b,hp',hw'⟩ := Tray.expandedCode_spec P (arrange P hp hi) F B hx hk ok good
    first right out hu ht C test
  obtain ⟨hq,eq,n⟩ := Bilinear.cropCode_spec _ h rows inner cols
  refine ⟨hq,c,b,?_,Nat.le_trans (Nat.le_trans (Nat.le_of_eq n) hw') ?_⟩
  · rw [combineCode,eq,hp',Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ pr
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _) _

set_option exponentiation.threshold 300000

def span (u v : Nat) := Nat.findGreatest (fun j => j^262144 ≤ min u v) (min u v)

theorem span_spec {u v : Nat} (hu : 0<u) (hv : 0<v) :
    let t := span u v
    0<t ∧ t^262144 ≤ u ∧ t^262144 ≤ v ∧ min u v < (t+1)^262144 := by
  let good := fun j : Nat => j^262144 ≤ min u v
  have ok : good 1 := by unfold good; rw [Nat.one_pow]; omega
  have h : 1 ≤ min u v := by omega
  have l : 1 ≤ span u v := Nat.le_findGreatest h ok
  have small : good (span u v) := Nat.findGreatest_spec h ok
  refine ⟨l,Nat.le_trans small (Nat.min_le_left _ _),Nat.le_trans small (Nat.min_le_right _ _),?_⟩
  apply Nat.lt_of_not_le
  intro bad
  have limit := Nat.le_trans (Nat.le_self_pow (by decide : 262144 ≠ 0) _) bad
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P:=good) limit bad)

def plug {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) [DecidableEq P.W] (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) : MM N M L :=
  let h := span_spec hu hv
  combineCode P hp F B hi hx hk hu rows inner cols h.1 (panelCode h.2.1 h.2.2.1 h.1)

instance plug_eq {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) [DecidableEq P.W] (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (B : Batch F u v)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) :
    DecidableEq (plug P hp F B hi hx hk hu hv rows inner cols).W :=
  let h := span_spec hu hv
  inferInstanceAs (DecidableEq (Fin _ × (panelCode h.2.1 h.2.2.1 h.1).W))

theorem plug_spec {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) [DecidableEq P.W] (ok : P.Correct) (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (good : F.multiple id 1) (B : Batch F u v)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) :
    let Q := plug P hp F B hi hx hk hu hv rows inner cols
    let t := span u v
    Q.Correct ∧
      ∃ groups, groups*t ≤ (P.products*(x*y) + cutoff P.products I * e)*t + cutoff P.products I*r ∧
        Q.products*t ≤ groups*(u*v*(t+15)) ∧
        Q.work ≤ groups*(100000000000*u*v) +
          (u*v*(x*y)*P.work + v*(y*k)*P.work + u*(x*k)*P.work) +
          cutoff P.products I*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  have h := span_spec hu hv
  let C := panelCode h.2.1 h.2.2.1 h.1
  obtain ⟨test,p,w₀⟩ := panelCode_spec h.2.1 h.2.2.1 h.1
  obtain ⟨hq,c,b,pr,w⟩ := combineCode_spec P ok hp F good B first right out hi hx hk hu
    rows inner cols h.1 C test p w₀
  refine ⟨hq,c,b,pr,Nat.le_trans w ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left _ (show P.x.gates.length ≤ P.work from by
      unfold Bilinear.work;omega)) (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega)))
    (Nat.mul_le_mul_left _ (by unfold Bilinear.work;omega)))) _

theorem produce {N M L a b c I x y k r e u v : Nat}
    (P : MM a b c) (ok : P.Correct) (hp : 0<P.products)
    (F : ListForm Int (Target I x y k) r e) (good : F.multiple id 1) (B : Batch F u v)
    (first : Plain B.first.gates) (right : Plain B.right.gates) (out : Plain B.decode.gates)
    (hi : 0<I) (hx : 0<x) (_hy : 0<y) (hk : 0<k) (hu : 0<u) (hv : 0<v)
    (rows : N≤a*x*u) (inner : M≤b*y*v) (cols : L≤c*k) :
    ∃ Q : MM N M L, ∃ t>0, t^262144 ≤ min u v ∧ min u v < (t+1)^262144 ∧ Q.Correct ∧
      ∃ groups, groups*t ≤ (P.products*(x*y) + cutoff P.products I * e)*t + cutoff P.products I*r ∧
        Q.products*t ≤ groups*(u*v*(t+15)) ∧
        Q.work ≤ groups*(100000000000*u*v) +
          (u*v*(x*y)*P.work + v*(y*k)*P.work + u*(x*k)*P.work) +
          cutoff P.products I*(B.first.cost + v*B.right.cost + u*B.decode.cost) := by
  have h := span_spec hu hv
  exact ⟨_,span u v,h.1,Nat.le_min.mpr ⟨h.2.1,h.2.2.1⟩,h.2.2.2,
    plug_spec P ok hp F good B first right out hi hx hk hu hv rows inner cols⟩

end ThinMatmul.Straight
