import SectionThreeBank

/-! Count all saved coefficient forms and charge the shared scans,
including their decoders, on the very same bank used in the expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ThinMatmul.SectionThree
open Polynomial Finset SharedScan
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d m R H g q : ℕ} {ε : ℝ}

def extras (R m d g q H : ℕ) := (rows R m d g q).card * (d*(H+H)+1)

/-- Each of the two signs is tested at each of the listed boundaries.
A single packet plan for each sign suffices for the whole batch. -/
def Scans (A : Factors K R m H) (hd : 0 < d) (hm : 0 < m) (g q : ℕ) (W : ℝ) :=
  ∃ (t γ : ℝ) (s : ℝ → Fin d → Fin m → ℝ), 0 < t ∧ 0 < γ ∧
    (∀ w ∈ tails m d g, ∃ σ : ℝ, |σ| = 1 ∧ (d:ℝ)*γ ≤ ∑ i, s σ i (w i)) ∧
    ∀ σ : ℝ, |σ| = 1 → ∃ pack : Pack d (γ/1), ∀ B ≥ d,
      (2 * (tests R m q:ℝ)) *
        bill hd (s σ) m B γ pack (fun _ j => layerWork m m (H+H) j) (d*(H+H)+1) ≤
          W * B * (m:ℝ)^d ∧
      ∀ S f, ∀ j ≤ q, ∀ w : Word d m, (d:ℝ)*γ ≤ ∑ i, s σ i (w i) →
        ReadsCoefficients (B := B) hd hm (s σ) pack (A.matrix g S f j) w ∧
        ∀ x : Word d m → K,
          (A.read g (S,f,j,w) (fun z => C (x z))).natDegree ≤ d*(H+H)

theorem scan_budget (hm : 0 < m) (he : 0 < ε) (R q H : ℕ) :
    ∃ ρ a W : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 ≤ a ∧ 0 < W ∧
    ∀ d g : ℕ, ∀ hd : 0 < d, ε*d ≤ (g:ℝ) →
      (extras R m d g q H:ℝ) ≤ a*((d:ℝ)+1)*m^d*ρ^d ∧
      ∀ (K : Type) [Field K] (A : Factors K R m H), Scans A hd hm g q W := by
  obtain ⟨t,ρ,ht,hp,hs,run⟩ := boundary_scans hm he
  let γ := t*ε/2
  have pos : 0 < γ := by unfold γ; positivity
  let a := (tests R m q:ℝ)*2*((H:ℝ)+H+1)
  let W := 2 * (tests R m q:ℝ) * (40000 * allowance m (H+H) / ((1-ρ)^2 * γ))
  have nn : 0 ≤ W := by unfold W; positivity
  refine ⟨ρ,a,W+1,hp,hs,by unfold a; positivity,by linarith,?_⟩
  intro d g hd ge
  constructor
  · have count := tail_bound (m := m) (ρ := ρ) ht ge (fun σ h => (run σ h d hd).2.1)
    unfold extras
    rw [num_rows,Nat.cast_mul,Nat.cast_mul]
    have deg : ((d*(H+H)+1:ℕ):ℝ) ≤ ((H:ℝ)+H+1)*(d+1) := by
      push_cast
      nlinarith [Nat.cast_nonneg (α:=ℝ) d, Nat.cast_nonneg (α:=ℝ) H]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left count (Nat.cast_nonneg _)) deg
      (Nat.cast_nonneg _) (by positivity)).trans ?_
    unfold a
    exact le_of_eq (by ring)
  · intro K _ A
    let s := fun (σ : ℝ) (_ : Fin d) => test (m:=m) ε t σ
    refine ⟨t,γ,s,ht,pos,?_,?_⟩
    · intro w hw
      have h := ge.trans (mem_filter.mp hw).2
      rcases le_abs.mp h with x | x
      · refine ⟨1,by simp,(test_iff w 1 ht).mpr ?_⟩
        simpa using x
      · refine ⟨-1,by simp,(test_iff w (-1) ht).mpr ?_⟩
        simpa using x
    · intro σ hσ
      obtain ⟨iff',_,pack,ok⟩ := run σ hσ d hd
      refine ⟨pack,fun B hB => ⟨?_,?_⟩⟩
      · have work := (ok B hB K (fun _ _ _ => 0) (H+H) (by simp)).1
        refine (mul_le_mul_of_nonneg_left work (by positivity : 0 ≤ 2*(tests R m q:ℝ))).trans ?_
        apply le_trans (b := W * B * (m:ℝ)^d)
        · unfold W γ;exact le_of_eq (by ring)
        · gcongr
          linarith
      · intro S f j _ w high
        obtain ⟨read,degree⟩ := (ok B hB K (A.matrix g S f j) (H+H)
          (A.matrix_degree g S f j)).2 w ((iff' w).mp high)
        refine ⟨read,fun x => ?_⟩
        rw [Factors.read_eq]
        exact degree x

end
end ThinMatmul.SectionThree
