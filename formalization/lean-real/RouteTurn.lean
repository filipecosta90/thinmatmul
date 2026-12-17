import RoutePoint
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings Node)
open ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {X Y Z R : Type} {s t l I Q U V W v a b c r n : Nat}
  {T D A B : Tensor K} {w : Batch} {e : Bool}
noncomputable section
open scoped Classical

namespace Test
variable {G J : Config s} {d d' : Rank w → Config s} {q : Rank w} {z : K}

variable {i j : Raw s}

theorem rawSame (G H : Config s) (e : G = H) :
    HEq (raw : G.X → Raw s) (raw : H.X → Raw s) := by subst H; rfl

omit [CommRing K] in
theorem At.rotate {T D : Tensor K} {c c' : Rank w → Tensor K}
    {m : Tables T c} {m' : Tables D c'} {r : T.X → Raw s} {t : (c q).X → Raw s}
    {r' : D.X → Raw s} {t' : (c' q).X → Raw s}
    (p : At T.xs (c q).xs (m q).left r t i j z)
    (a : T = D) (b : c = c') (hm : HEq m' m) (hr : HEq r' r) (ht : HEq t' t) :
    At D.xs (c' q).xs (m' q).left r' t' i j z := by
  subst D c'
  rw [eq_of_heq hm,eq_of_heq hr,eq_of_heq ht]
  exact p


theorem face_left {g : View K G d} (h : w.held = 0) (p : AtX g q i j z) :
    AtX (face g) q i j z := by

  apply At.rotate (m:=g) (r:=raw) (t:=raw) (q:=q) (s:=s) p
  · simp only [rotate,h,ite_true]
  · simp only [rotate,h,ite_true]
  · unfold face
    dsimp only [id_eq]
    rw [dite_eq_left h]
    exact mpr ..
  · exact rawSame (rotate w.held G) G (by simp only [rotate,h,ite_true])
  · exact rawSame (rotate w.held (d q)) (d q) (by simp only [rotate,h,ite_true])


theorem face_right {g : View K G d} (h : w.held = 2) (p : AtY g q i j z) :
    AtX (face g) q i j z := by
  have hn : w.held ≠ 0 := by omega
  have hj : w.held ≠ 1 := by omega
  apply At.rotate (m:=fun i => (g i).cycle) (r:=raw) (t:=raw) (q:=q) (s:=s) p
  · simp only [rotate,hn,hj,ite_false,Config.tensor_turn]
  · simp only [rotate,hn,hj,ite_false,Config.tensor_turn]
  · unfold face
    dsimp only [id_eq]
    rw [dite_eq_right hn,dite_eq_right hj]
    exact mpr ..
  · exact rawSame (rotate w.held G) G.turn (by simp only [rotate,hn,hj,ite_false])
  · exact rawSame (rotate w.held (d q)) (d q).turn (by simp only [rotate,hn,hj,ite_false])


theorem face_out {g : View K G d} (h : w.held = 1) (p : AtZ g q i j z) :
    AtX (face g) q i j z := by
  have hn : w.held ≠ 0 := by omega
  apply At.rotate (m:=fun i => (g i).cycle.cycle) (r:=raw) (t:=raw) (q:=q) (s:=s) p
  · simp only [rotate,ite_eq_right hn,ite_eq_left h,Config.tensor_turn]
  · simp only [rotate,ite_eq_right hn,ite_eq_left h,Config.tensor_turn]
  · unfold face
    dsimp only [id_eq]
    rw [dite_eq_right hn,dite_eq_left h]
    exact mpr ..
  · exact rawSame (rotate w.held G) G.turn.turn (by simp only [rotate,ite_eq_right hn,ite_eq_left h])
  · exact rawSame (rotate w.held (d q)) (d q).turn.turn (by simp only [rotate,ite_eq_right hn,ite_eq_left h])


end Test
end
end ThinMatmul.PackedBranch.Parallel

