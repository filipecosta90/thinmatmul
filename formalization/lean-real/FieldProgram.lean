import FieldLaunch
/-! A deterministic launcher from the actual three dimensions. -/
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

theorem generated (hd : 0<d) (hr : 1≤R) (hv : 0≤V) :
    ∃ T : Mesh.Tariff, Measured T ∧ ∃ (M : ℝ) (C w : ℕ), 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let x := logb 2 n
      let h := n.log2 / (16*d)
      x ≤ windowRatio (1/(d:ℝ)) * ((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*x ∧
      ∀ s : Size, s.a+s.b ≤ R → ∀ i j l : ℝ, [i,j,l].Perm [s.a,s.b,s.c] →
        1/(d:ℝ) ≤ i+l → ∀ p r : ℕ, ∀ hp : 2≤p, 0<r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^V →
        Program (checking T) T C h w ⌈(n:ℝ)^i⌉₊ ⌈(n:ℝ)^j⌉₊ ⌈(n:ℝ)^l⌉₊ hp r
          ((2:ℝ)^((s.x+M*(logb 2 x/x)^(2/5:ℝ))*x)) := by
  obtain ⟨T,meas,M,C,w,hm,all⟩ := integral hd hr hv
  refine ⟨T,meas,M,C,w,hm,?_⟩
  filter_upwards [all] with n hn
  exact ⟨hn.1,hn.2.1,fun s hs i j l perm bound p r hp hr' fit =>
    (hn.2.2 s hs i j l perm bound p r hp hr' fit).program⟩

end ThinMatmul.Aspect.Mesh.Field
