import ThinMatmul.GroupedBlock

/-! Appendix I, with the outer circuit and all its costs discharged
for one vector. Use the same program for products and work. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind ScanCircuit MultiTensor IntegralList GroupedCopies ThreeSteps GroupingCost
open FiniteFormula OuterBlocks Transpose
universe w
variable {K : Type w} [CommRing K] {a b x y z d r e u v n t N M C φ : Nat}

local instance vectorTargetEq : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Block d x y))

variable (F : ListForm K (Target d x y z) r e)

set_option exponentiation.threshold 262144 in
theorem one_vector (s : Size) (f : Copies.Hom Int K) (ok : F.multiple f.map 1)
    (available : a*b ≤ d) (hn : 0 < n) (lo : n ≤ t) (hi : t ≤ 2*n)
    (hq : s.q = s.x/t) (pos : 0 < s.q)
    (left : 2^(s.q/n^2) ≤ a) (right : 2^(s.q/n^2) ≤ b)
    (copies : Close (2^(s.q/n^2)) (2^φ) d ((a+1)*(b+1)))
    (extra : e*2^(s.q/n^2) ≤ (d*(x*y))*2^φ)
    (ha : 0 < a*x) (hb : 0 < b*y)
    (lo₁ : a*x*2^(s.q/n^2) ≤ N) (lo₂ : b*y*2^(s.q/n^2) ≤ M)
    (eu : u = (N+a*x-1)/(a*x)) (ev : v = (M+b*y-1)/(b*y))
    (round : Close (2^(s.q/n^2)) 3 (N*M) s.area)
    (fit : s.q ≤ C) (large : 2^((C+C)*262144) ≤ min u v)
    (terms : r ≤ (a*x)*(b*y)*2^C) (constant : 100000000000 ≤ 2^φ)
    (maps : s.q ≤ u*v → ∃ B : Batch F u v,
      (y*z*b + B.right.cost) + (B.decode.cost + x*z*d) ≤
        (a*x)*(b*y)*2^C ∧
      (u*v)*(x*y*(a*b)) + B.first.cost ≤ (a*x)*(b*y)*(u*v)*2^φ) :
    ∃ p : BlockProgram K N M z, p.Correct ∧
      Fits s (13+3*φ) (s.x/(4*n^3)) p.work p.products := by
  let R := vectorOuter K available
  let P := vectorPorts K available
  have bound : s.q ≤ u*v → ∃ B : Batch F u v,
      (y*z*P.right.cost + B.right.cost) + (B.decode.cost + x*z*P.out.cost) ≤
        (a*x)*(b*y)*2^C ∧
      (u*v)*(x*y*P.left.cost) + B.first.cost ≤ (a*x)*(b*y)*(u*v)*2^φ := by
    obtain ⟨lc,rc,oc⟩ := vector_cost (K := K) available
    unfold P
    rw [lc,rc,oc]
    exact maps
  obtain ⟨G,m,plan,D,hm,hu,rows,valid,inner,_,fits,_⟩ :=
    transfer F R P s f ok hn lo hi hq pos left right copies extra ha hb lo₁ lo₂ eu ev
      round fit large terms constant bound
  let p : BlockProgram K N M z :=
    ⟨Keys d x y e, Fin r, inferInstance, inferInstance, a*x,b*y,1*z,u,v,m,
      recipe F (lift R x y z),G,plan,D,hm,hu,rows,inner,by simp⟩
  exact ⟨p, p.correct (correct F _ f ok) valid, fits⟩

end ThinMatmul.GroupedRect.Combine
