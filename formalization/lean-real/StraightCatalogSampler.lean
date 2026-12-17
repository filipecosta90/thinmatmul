import StraightCatalog
import StraightRecursiveCost

/-! The sampler used in every modulus has the same integer cutoff. We
count its candidate arithmetic, including both recursion graphs, and
bound the width of every partial sum and partial product. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.BudgetTransfer
open ShortListScale ScanCost Sampler
variable {n q t d C L : ℕ} {A ρ : ℝ}

theorem Realized.room (g : Realized n q L ρ A) (size : A+1 ≤ n) :
    2^q ≤ g.F.x * g.F.y := by
  have x := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).1
  have y := g.valid.fits.nonempty.trans_le (le_min_iff.mp g.valid.fits.fits).2
  have score := mul_le_mul_of_nonneg_right size (Nat.cast_nonneg (α:=ℝ) q)
  have a : (2:ℝ)^q ≤ (g.F.x:ℝ)*g.F.y := by
    apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (by positivity) (by positivity)).mp
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    linarith only [score,(abs_le.mp g.valid.rows).1,(abs_le.mp g.valid.cols).1,
      Nat.cast_nonneg (α:=ℝ) q]
  exact_mod_cast a

namespace PacketCost

def integerCut (n C t : ℕ) := cutoff t (2^(C*(n*BlockVariance.sigma n)))

theorem threshold (p : WideList.Parameters n (Φ n) q t d) :
    Greedy.count (ratio n d) (rationalCap n d C) t = integerCut n C t := by
  let a := 2^(C*(n*BlockVariance.sigma n))
  have ap : 0 < a := Nat.two_pow_pos _
  have pos := StoppedCode.rate_pos p
  have eq (i : ℕ) :
      (t:ℚ)*ratio n d ≤ (i:ℚ)*rationalCap n d C ↔ t ≤ i*a := by
    have e : rationalCap n d C = a*ratio n d := by simp [rationalCap,a]
    rw [e,← mul_assoc,mul_le_mul_iff_left₀ pos]
    exact_mod_cast Iff.rfl
  apply Greedy.least_eq
  · exact decide_eq_true ((eq _).mpr ((cutoff_le_iff ap).mp (le_refl _)))
  · intro j h
    exact (cutoff_le_iff ap).mpr ((eq j).mp (of_decide_eq_true h))
  · exact (cutoff_le_iff ap).mpr (Nat.le_mul_of_pos_right _ ap)

def packetWidth (n C t : ℕ) := cutoff (2304*t) (integerCut n C t)

theorem packet_eq {K : Type} [Lean.Grind.CommRing K]
    (p : WideList.Parameters n (Φ n) q t d)
    (h : ratio n d ≤ rationalCap n d C) (left : K → Prop) :
    (PlainPacket.Computed.construct left (StoppedCode.rate_pos p) h p.positive.2.1).1.D =
      packetWidth n C t := by
  unfold packetWidth
  rw [← threshold p]
  rfl

theorem width_le (p : WideList.Parameters n (Φ n) q t d) :
    packetWidth n C t ≤ 2304*t := by
  have hk : 0 < integerCut n C t := by
    by_contra! h
    have a := (cutoff_le_iff (Nat.two_pow_pos (C*(n*BlockVariance.sigma n)))).mp h
    rw [Nat.zero_mul] at a
    exact p.positive.2.1.not_ge a
  exact (cutoff_le_iff hk).mpr (Nat.le_mul_of_pos_right _ hk)

def trials (n C t : ℕ) :=
  Greedy.allTables t (packetWidth n C t) (integerCut n C t)

def bits (n C t : ℕ) := 2*t+t*((96+packetWidth n C t)*t)+1

def operations (n C t : ℕ) :=
  ((trials n C t).map Greedy.cost).sum

theorem precision (n C t : ℕ) (B : Greedy.Matrix) (mem : B ∈ trials n C t) :
    (∀ y ∈ B, ∀ v : List ℕ, v.Sublist y → v.prod < 2^bits n C t) ∧
    ∀ l : Greedy.Matrix, l.Sublist B → Greedy.value l < 2^bits n C t := by
  let P := Greedy.total_budget t (packetWidth n C t) (integerCut n C t)
  refine ⟨fun y hy v hv => (P.product B mem y hy v hv).trans_lt ?_,
    (Greedy.total_arithmetic t (packetWidth n C t) (integerCut n C t)).2 B mem⟩
  exact Nat.pow_lt_pow_right (by decide) (by unfold bits; omega)

theorem resources {N : ℕ} (p : WideList.Parameters n (Φ n) q t d)
    (room : 2^q ≤ N) :
    (trials n C t).length ≤ 2400*N^3 ∧
    operations n C t ≤ 2400*2401*N^7 ∧ bits n C t ≤ 2403*N^3 := by
  have tq : t ≤ q := by
    rw [p.power]
    exact (cutoff_le_iff (Nat.pow_pos p.positive.1)).mpr
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos p.positive.1))
  have b := (Nat.pow_le_pow_right (by decide : 0 < 2) tq).trans room
  have le := Nat.lt_two_pow_self.le.trans b
  have np := p.positive.2.1.trans_le le
  have w : 96 + packetWidth n C t ≤ 2400*N := by
    have := width_le (C:=C) p
    omega
  have h : (96+packetWidth n C t)*t ≤ 2400*N^2 := by
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul w le
  have a : (96+packetWidth n C t)*t*t ≤ 2400*N^3 := by
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul h le
  have big : (96+packetWidth n C t)*t+1 ≤ 2401*N^2 := by
    have := Nat.pow_pos np (n:=2)
    omega
  have m : 2^(2*t) ≤ N^2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left b _
  refine ⟨(Greedy.total_budget t _ _).trials.trans a,
    (Greedy.total_arithmetic t _ _).1.trans ?_,?_⟩
  · exact (Nat.mul_le_mul (Nat.mul_le_mul a m) big).trans_eq (by ring)
  · unfold bits
    have h3 : N ≤ N^3 := Nat.le_self_pow (by decide) N
    rw [Nat.mul_comm t (_*_)]
    omega

theorem polynomial (g : Realized n q L ρ A) (large : A+1 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    let M := g.F.x * g.F.y
    operations n C t * (bits n C t)^2 ≤ 2400*2401*2403^2*M^13 := by
  obtain ⟨_,op,h⟩ := resources (C:=C) p (g.room large)
  exact (Nat.mul_le_mul op (Nat.pow_le_pow_left h 2)).trans_eq (by ring)

end PacketCost
end ThinMatmul.BudgetTransfer
