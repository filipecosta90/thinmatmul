import ThinMatmul.ShortGridBounds

/-! Section 3, from the short list and its linear map bounds to
one correctly cropped program with the two arithmetic bounds. -/
namespace ThinMatmul.ShortGrid
open Lean.Grind GroupedRect FiniteFormula GroupedRect.Combine IntegralList GroupedCopies
universe w
variable {K : Type w} [CommRing K] {d x y z r e h u v N L T E W : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e)

set_option exponentiation.threshold 262144 in
theorem square (f : Copies.Hom Int K) (ok : F.multiple f.map 1) (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (zx : z ≤ x) (zy : z ≤ y)
    (hroot : h = Nat.sqrt d) (pos : 0 < T) (he : 0 < E)
    (keys : e*T ≤ d*(x*y)) (terms : r ≤ d*(x*y)*E)
    (a : h*x*T ≤ N) (b : h*y*T ≤ N)
    (eu : u = (N+h*x-1)/(h*x)) (ev : v = (N+h*y-1)/(h*y))
    (large : (13*E*T)^262144 ≤ min u v)
    (B : Batch F u v) (right : B.right.cost ≤ d*(x*y)*E)
    (decode : B.decode.cost ≤ d*(x*y)*E) (first : B.first.cost ≤ u*v*(d*(x*y))*W)
    (width : L ≤ z) :
    ∃ p : BlockProgram K N N L, p.Correct ∧
      p.formula.pool.size = (h*x)*(h*y)+e ∧ p.formula.wires.size ≤ r ∧
      p.products*T ≤ N*N*(T+383) ∧ p.work ≤ N*N*(2400000000008+16*W) := by
  have hh : 0 < h := by
    have hlt := Nat.lt_succ_sqrt d
    rw [← hroot] at hlt
    by_cases eq : h = 0
    · rw [eq] at hlt; omega
    · omega
  have fit : h*h ≤ d := by rw [hroot]; exact Nat.sqrt_le _
  have size : d*(x*y) ≤ 4*((h*x)*(h*y)) := by rw [hroot]; exact volume hd x y
  have both := Nat.lt_of_lt_of_le (Nat.pow_pos
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 13) he) pos)) large
  have rows := (GroupingCost.round_up (Nat.mul_pos hh hx) a).1
  have inner := (GroupingCost.round_up (Nat.mul_pos hh hy) b).1
  have round := GroupingCost.two_sides (Nat.mul_pos hh hx) (Nat.mul_pos hh hy) pos a b
  rw [← eu] at rows round
  rw [← ev] at inner round
  obtain ⟨p,m,pok,hm,under,over,pool,wires,price,work⟩ :=
    panels F B f ok fit both rows inner width
  have room := root_large large over
  have sub : m*m ≤ min u v := by
    rw [← Nat.pow_two]
    exact Nat.le_trans (Nat.pow_le_pow_right hm (by decide : 2 ≤ 262144)) under
  obtain ⟨wide,kept,clock,bill⟩ :=
    allowances pos he room sub size zx zy hh keys terms right decode first
  exact ⟨p,pok,pool,wires,relative pos wide kept clock round price,
    work_bound pos wide kept clock round bill work⟩

end ThinMatmul.ShortGrid
