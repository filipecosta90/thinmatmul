import ThinMatmul.GroupedRectCrop
import ThinMatmul.GroupingCostRecipe

/-! Choose a maximal panel width and use the grouped rectangular
cost estimate for the same program whose padded outputs are read. -/
namespace ThinMatmul.GroupedRect.Recipe
open Lean.Grind ThreeSteps GroupingCost ScanCircuit
universe w
variable {K : Type w} [CommRing K] {A Q : Type} [DecidableEq A] [DecidableEq Q]
  {a b k u v n t I H₁ H₂ X Y N M C φ : Nat}

set_option exponentiation.threshold 262144 in
theorem transfer (F : Recipe K a b k A Q) (ok : F.Correct) (s : Size)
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
    (terms : F.wires.size ≤ a*b*2^C) (constant : 100000000000 ≤ 2^φ)
    (maps : s.q ≤ u*v → ∃ G : F.Networks u v,
      G.right.cost + G.decode.cost ≤ a*b*2^C ∧ G.first.cost ≤ a*b*(u*v)*2^φ) :
    ∃ (G : F.Networks u v) (m : Nat) (P : Panel.Plan u v m) (D : Panel.Fast K P)
      (hm : 0 < m) (hu : 0 < u) (rows : N ≤ a*u),
      D.Valid ∧ M ≤ b*v ∧ s.q ≤ u*v ∧
      Fits s (13+3*φ) (s.x/(4*n^3)) (F.work G D) (F.products P) ∧
      ∀ (L : Nat) (width : L ≤ k) x y o, F.crop G D hm hu rows width x y o =
        sumOn (List.finRange M) (fun j => x (o.1,j)*y (j,o.2)) := by
  have both := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) large
  have hu := Nat.lt_of_lt_of_le both (Nat.min_le_left ..)
  have arrays : s.q ≤ u*v := by
    have c : s.q ≤ (C+C)*262144 :=
      Nat.le_trans fit (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_mul_of_pos_right _ (by decide)))
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) c)
        (Nat.le_trans large (Nat.le_trans (Nat.min_le_right ..) (Nat.le_mul_of_pos_left _ hu))))
  obtain ⟨G,other,first⟩ := maps arrays
  obtain ⟨m,hm,P,D,valid,under,over,_,_,prod,work,_⟩ := F.grouping G ok both
  obtain ⟨rows,inner,_,bounds⟩ := GroupingCost.recipe s F G D hn lo hi hq pos left right
    copies list size₁ size₂ ha hb lo₁ lo₂ eu ev round fit large under over terms other first
    (Nat.le_trans work (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ constant))) prod
  exact ⟨G,m,P,D,hm,hu,rows,valid,inner,arrays,bounds,
    fun _ width x y => F.crop_correct G D hm hu rows width x y valid ok inner⟩

end ThinMatmul.GroupedRect.Recipe
