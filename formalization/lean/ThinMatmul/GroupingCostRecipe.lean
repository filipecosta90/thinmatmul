import ThinMatmul.GroupingCostScale
import ThinMatmul.GroupedRect

/-!
# The transfer estimate for the actual rectangular panel schedule

Use the network bounds after substitution of the outer circuit. The
conclusion covers the padded dimensions, the number of positions for
batched first-form evaluation and the two arithmetic budgets.
-/
namespace ThinMatmul.GroupingCost
open Lean.Grind ThreeSteps GroupedRect
universe w
variable {K : Type w} [CommRing K] {A Q : Type} [DecidableEq A]
  {a b k u v m n t I H₁ H₂ X Y N M C φ : Nat}

set_option exponentiation.threshold 262144 in
theorem recipe (s : Size) (F : Recipe K a b k A Q) (G : F.Networks u v)
    {P : Panel.Plan u v m} (D : Panel.Fast K P)
    (hn : 0 < n) (lo : n ≤ t) (hi : t ≤ 2*n)
    (hq : s.q = s.x/t) (pos : 0 < s.q)
    (left : 2^(s.q/n^2) ≤ H₁) (right : 2^(s.q/n^2) ≤ H₂)
    (copies : Close (2^(s.q/n^2)) (2^φ) I ((H₁+1)*(H₂+1)))
    (list : Close (2^(s.q/n^2)) (2^φ) F.pool.size (I*(X*Y)))
    (size₁ : a = H₁*X) (size₂ : b = H₂*Y) (ha : 0 < a) (hb : 0 < b)
    (lo₁ : a*2^(s.q/n^2) ≤ N) (lo₂ : b*2^(s.q/n^2) ≤ M)
    (eu : u = (N+a-1)/a) (ev : v = (M+b-1)/b)
    (round : Close (2^(s.q/n^2)) 3 (N*M) s.area)
    (fit : s.q ≤ C) (large : 2^((C+C)*262144) ≤ min u v)
    (under : m^262144 ≤ min u v) (over : min u v < (m+1)^262144)
    (terms : F.wires.size ≤ a*b*2^C)
    (other : G.right.cost + G.decode.cost ≤ a*b*2^C)
    (first : G.first.cost ≤ a*b*(u*v)*2^φ)
    (panel : D.work ≤ 2^φ*u*v) (prod : P.products*m ≤ u*v*(m+15)) :
    N ≤ a*u ∧ M ≤ b*v ∧ s.q ≤ u*v ∧
    Fits s (13+3*φ) (s.x/(4*n^3))
      (G.first.cost + v*G.right.cost + (F.panels m).length * D.work + u*G.decode.cost)
      ((F.panels m).length * P.products) := by
  obtain ⟨save,hq',_⟩ := saving hn lo hi hq pos
  obtain ⟨room,small⟩ := panel_floor large under over
  obtain ⟨wide,count,vec,arr⟩ := panel_size fit (Nat.pow_le_pow_right (by decide) hq')
    room small terms other
  obtain ⟨a',b',bound⟩ := one_step left right copies list (Nat.le_refl _) (Nat.le_refl _)
    size₁ size₂ ha hb lo₁ lo₂ eu ev round count (F.panel_count m) wide small first vec
    panel prod (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨a',b',arr,ThreeSteps.transfer bound (Nat.le_refl _) save⟩

end ThinMatmul.GroupingCost
