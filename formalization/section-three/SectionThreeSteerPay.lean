import SectionThreeHalfLaunch
import SectionThreeSteerReady

/-! Pay for a first root of length n from at least 2^(2n) copies.
The quadratic group allowance increases the logarithmic error
budget by one power, as charged in the suffix invariant. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
noncomputable section
namespace ThinMatmul.Border.Grow.Half
open Real Paired
open Fine (pow lg grid leak band)
open Tail.Toss.Root (factor slope Pass occupation)
open Rate (ell)
universe u

theorem half_pay {K : Type u} [Field K] {n d J P k : ℕ} {V : Box} {R x δ ρ σ α a₀ : ℝ}
    {v : ℝ → ℝ} (hd : 0<δ) (hu : δ≤1/4) (hr : 1≤R)
    (large : (⌈12000/Flex.c δ⌉₊:ℝ)^2 + factor δ ≤ R)
    (hl : 16 ≤ ell x) (hx : 128 ≤ x) (sz : 20000*R*(ell x:ℝ)^3 ≤ d)
    (mass : R*(ell x:ℝ)^4 ≤ n) (dn : d ≤ n) (small : (n:ℝ)≤x)
    (lo : δ≤σ) (up : σ≤1-δ) (init : Fine.Seed V ρ d (2*d) (Flex.c δ))
    (many : pow (2*(n:ℝ))≤J) (hf : ∀ t,0≤v t ∧ v t≤1)
    (likely : α ≤ Occupancy.occupy (Tail.Toss.times n) false v)
    (high : α≤1) (ap : 0≤a₀)
    (later : ∀ (W:Box) (m:ℕ), pow ((n:ℝ)-151*R*(ell x:ℝ)^3) ≤ m → ∀ {a : Tail.Jobs} {b : List Bool},
      a.map Prod.fst = Dyadic.times ℝ (Tail.Toss.wide n) → (∀ z ∈ a, 0<z.1 ∧ 2*z.1≤1) →
      b.length = (Tail.moves a).length → Pass n σ (slope δ) (factor δ) (ell x) a b →
      ∀ t : ℕ, (t:ℝ) ≤ R*ell x*ell x → (t:ℝ)*(14*Grid.loss (grid (ell x))) ≤ 1/2 →
      Close (grid (ell x)) t V W (scores a b) → Earn K W m P k (v (occupation a b)-a₀)) :
    Earn K V J P k (α-(a₀+4*(1/x))) := by
  obtain ⟨q,h⟩ := budget hd hu large hl hx sz dn small
  have ll := Fine.big hl
  have lp : 1 ≤ (ell x:ℝ) := by linarith
  have rp : 1 ≤ R*ell x := one_le_mul_of_one_le_of_one_le hr lp
  have hn : R*ell x*(ell x:ℝ)^3 ≤ n := by
    rw [show R*ell x*(ell x:ℝ)^3 = R*(ell x:ℝ)^4 by ring]
    exact mass
  have hy : (n:ℝ)/2 + ell x + 2 ≤ 2*n-n := by
    linarith only [ll,h.span,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (ell x)) h.qp]
  obtain ⟨I,fit,hi,payment⟩ := pay_size rp hl hx hn small hy many
  obtain ⟨z,toss⟩ := Tail.Toss.Root.exact_reward hd (by linarith : 2≤x)
    small lo up (ell_log x) v hf
  rw [←Tail.Toss.Root.mesh_exact] at toss
  have times := Fine.schedule_eq n z
  obtain ⟨g,groups,eq,time,ok,dr,ready⟩ := Budget.prepare (σ:=σ) h init hi hf times
  have mx : (q:ℝ) ≤ R*ell x*ell x := by rw [mul_assoc,←sq]; exact h.rate
  have gt := (Nat.cast_le.mpr time).trans mx
  obtain ⟨cost,err,save⟩ := payment g.length gt
  have xp : 1 ≤ x := by linarith
  have vx : 0 < x := by linarith
  have neg : 1/x^5 ≤ 1/x := one_div_le_one_div_of_le vx
    (le_self_pow₀ xp (by decide : 5 ≠ (0:ℕ)))
  refine Half.pay groups eq (Fine.grid_fine hl) time init.pos fit ready cost err
    (by positivity) (by rw [←mul_div_assoc,div_le_iff₀ vx];linarith) hf
    ((sub_le_sub likely neg).trans toss) high ap ?_
  intro W m number b len pass close
  have keep := save _ (Partition.retain hl mx time)
  rw [show 2*(n:ℝ)-n-151*(R*ell x)*(ell x:ℝ)^2 = n-151*R*(ell x:ℝ)^3 by ring] at keep
  exact later W m (keep.trans number) times ok len pass g.length gt dr close

end ThinMatmul.Border.Grow.Half
end
