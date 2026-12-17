import UniformEarly
import RamMeasured

/-! Use reciprocal integer lower bounds for the sum of the
outer powers. The word cut then reduces to division of n.log2.
The coefficient of the exponent error never enters the algorithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

open WordRAM.Uniform (exact_side)

theorem integer_cut (hn : 0<n) (hd : 0<d) :
    cut (1/(d:ℝ)) n = n.log2 / (16*d) := by
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  have f : fraction (1/(d:ℝ)) = 1/(16*(d:ℝ)) := by
    have u : (1:ℝ)/d/16 = 1/(16*(d:ℝ)) := by field_simp
    rw [fraction,u,min_eq_right]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hp : 0 < 16*d := by positivity
  have pos : 0 ≤ logb 2 (n:ℝ) := logb_nonneg (by norm_num)
    (by exact_mod_cast hn)
  have conv (k : ℕ) :
      k ≤ cut (1/(d:ℝ)) n ↔ k ≤ n.log2 / (16*d) := by
    rw [cut,f,Nat.le_floor_iff (by positivity),Nat.le_div_iff_mul_le hp,
      div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    constructor
    · intro b
      apply floor_cap hn
      push_cast;exact b
    · intro b
      have := (Nat.cast_le (α:=ℝ)).mpr b
      push_cast at this
      exact this.trans (log_cap hn)
  exact Nat.le_antisymm ((conv _).mp le_rfl) ((conv _).mpr le_rfl)

theorem one_cut (hn : 0<n) : cut 1 n = n.log2 / 16 := by
  simpa using integer_cut hn (Nat.zero_lt_one)

theorem integral (hd : 0<d) (hr : 1≤R) (hv : 0≤V) :
    ∃ T : Mesh.Tariff, Measured T ∧ ∃ (M : ℝ) (C w : ℕ), 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let x := logb 2 n
      let h := n.log2 / (16*d)
      x ≤ windowRatio (1/(d:ℝ)) * ((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*x ∧
      ∀ s : Size, s.a+s.b ≤ R → ∀ i j l : ℝ, [i,j,l].Perm [s.a,s.b,s.c] →
        1/(d:ℝ) ≤ i+l → ∀ p r : ℕ, ∀ hp : 2≤p, 0<r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^V →
        Run (checking T) T C h w ⌈(n:ℝ)^i⌉₊ ⌈(n:ℝ)^j⌉₊ ⌈(n:ℝ)^l⌉₊ hp r
          ((2:ℝ)^((s.x+M*(logb 2 x/x)^(2/5:ℝ))*x)) := by
  obtain ⟨T,billed,proof⟩ := clock
  obtain ⟨M,hm,C,w,run⟩ := proof R (1/(d:ℝ)) V hr (by positivity) hv
  refine ⟨T,billed,M,C,w,hm,?_⟩
  filter_upwards [run,eventually_gt_atTop 0] with n h hn
  dsimp only at h
  rw [integer_cut hn hd] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro s hs i j l p small m r hp hr' fit
  have out := h.2.2 s hs i j l p small m r hp hr' fit
  rw [exact_side hn i,exact_side hn j,exact_side hn l] at out
  exact out

end ThinMatmul.Aspect.Mesh.Field
