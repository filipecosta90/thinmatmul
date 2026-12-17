import ThinMatmul.GroupedRectOuterMaps
import ThinMatmul.GroupedRectTransfer

/-! The transfer bound for simultaneous short lists and actual
outer maps, before and after a crop on the three dimensions. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind ScanCircuit MultiTensor IntegralList GroupedCopies ThreeSteps GroupingCost
open FiniteFormula OuterBlocks Transpose
universe w
variable {K : Type w} [CommRing K] {a b k x y z d r e u v n t N M C φ : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Block d x y))

variable (F : ListForm K (Target d x y z) r e) (R : Outer K a b k d) (P : Ports R)

theorem compose (B : Batch F u v) :
    ∃ G : (recipe F (lift R x y z)).Networks u v,
      G.first.cost = (u*v)*(x*y*P.left.cost) + B.first.cost ∧
      G.right.cost = y*z*P.right.cost + B.right.cost ∧
      G.decode.cost = B.decode.cost + x*z*P.out.cost := by
  let S := substitute R P x y z
  refine ⟨networks F _ B S,?_⟩
  obtain ⟨l,m,h⟩ := substitute_cost R P x y z
  rw [← l,← m,← h]
  exact cost F _ B S

set_option exponentiation.threshold 262144 in
theorem transfer (s : Size) (f : Copies.Hom Int K) (ok : F.multiple f.map 1)
    (hn : 0 < n) (lo : n ≤ t) (hi : t ≤ 2*n)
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
      (y*z*P.right.cost + B.right.cost) + (B.decode.cost + x*z*P.out.cost) ≤
        (a*x)*(b*y)*2^C ∧
      (u*v)*(x*y*P.left.cost) + B.first.cost ≤ (a*x)*(b*y)*(u*v)*2^φ) :
    let T := recipe F (lift R x y z)
    ∃ (G : T.Networks u v) (m : Nat) (plan : Panel.Plan u v m) (D : Panel.Fast K plan)
      (hm : 0 < m) (hu : 0 < u) (rows : N ≤ a*x*u),
      D.Valid ∧ M ≤ b*y*v ∧ s.q ≤ u*v ∧
      Fits s (13+3*φ) (s.x/(4*n^3)) (T.work G D) (T.products plan) ∧
      ∀ (L : Nat) (width : L ≤ k*z) X Y o, T.crop G D hm hu rows width X Y o =
        sumOn (List.finRange M) (fun j => X (o.1,j)*Y (j,o.2)) := by
  let T := recipe F (lift R x y z)
  have list := list_count (Nat.le_of_eq (key_count F (lift R x y z))) extra
  have wires : T.wires.size ≤ (a*x)*(b*y)*2^C := by
    simpa only [T,recipe,Schedule.size_fin] using terms
  refine T.transfer (correct F _ f ok) s hn lo hi hq pos left right copies list
    rfl rfl ha hb lo₁ lo₂ eu ev round fit large wires constant ?_
  intro many
  obtain ⟨B,vectors,first⟩ := maps many
  obtain ⟨G,l,m,h⟩ := compose F R P B
  exact ⟨G,by rw [m,h]; exact vectors,by rw [l]; exact first⟩

end ThinMatmul.GroupedRect.Combine
