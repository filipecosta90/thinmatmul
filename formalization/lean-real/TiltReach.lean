import TiltExplore
import TiltPlace
import TiltEntrance

/-! For every sufficiently large integer scale the three stations
produce a program fitting the real-valued targets. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M n u v L m d r t a b K : ℕ}

open IntegerScale (child child_eq)

def Goal (g : Stations n u v t L) (C D ρ x : ℝ) :=
  let q := SharpBoundary.quotient L D n x
  Φ n ≤ q ∧ (q:ℝ) ≤ x/n ∧
  ∀ M : ℕ, M^2 ≤ n → ∀ K : ℕ, (K:ℝ) ≤ (2:ℝ)^(κ ρ*x + 2*κ ρ*M*q - (1+3*C)*q) →
    Under (g.loop (rows ρ x) (cols ρ x) K)
      (vol x*wideFactor n q M (slack L+42))

theorem reaches (g : Stations n (s n) (s (s n)) t L) (ht : 2 ≤ t)
    (lo : 1/(t:ℝ) ≤ ρ) (hi : ρ ≤ 1-1/(t:ℝ))
    (ac : slack L+42 ≤ C) (cp : 1 ≤ C) (enough : 2 ≤ 1/(t:ℝ)*C)
    (first : OuterLevels (1/t) (slack L) C D L n)
    (mid : Available (1/t) (slack L) C D L (s n))
    (end₀ : Available (1/t) (slack L) C D L (s (s n)))
    (big : 3*(n:ℝ)*Φ n ≤ x) : Goal g C D ρ x := by
  obtain ⟨many,_,high,get⟩ := first.2 ρ x lo hi big
  refine ⟨many,high,?_⟩
  intro M hm K width
  obtain ⟨a,b,c,mem⟩ := g.covers ht lo hi M hm
  obtain ⟨y,f⟩ := get M hm a
  obtain ⟨z,h⟩ := (mid.2 ρ y lo hi f.1.room).2.2.2 b
  obtain ⟨w,i⟩ := (end₀.2 ρ z lo hi h.1.room).2.2.2 c
  have successful := three a b c f h i (by positivity) lo hi ac cp enough end₀.1
  refine g.hit hm mem (successful.choose ?_)
  convert width using 2
  ring

theorem stations (ht : 2 ≤ t) (hl : 184921 ≤ L) :
    ∀ᶠ n : ℕ in atTop, Stations n (child n) (child (child n)) t L := by
  obtain ⟨N,p⟩ := Flat.Tilt.prepare_paid hl ht
  obtain ⟨J,q⟩ := Flat.prepare_paid hl ht
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop J,
    grows.eventually (eventually_ge_atTop J),grows.eventually (grows.eventually
      (eventually_ge_atTop J))] with n hn hj hu hv
  have first := child_eq (n:=n) (by have := (q n hj).large; omega)
  rw [first,child_eq (n:=s n) (by have := (q _ hu).large;omega)]
  exact ⟨hl,p n hn,q n hj,q _ hu,q _ hv⟩

end ThinMatmul.Cascade.Compile.Guarded.First
