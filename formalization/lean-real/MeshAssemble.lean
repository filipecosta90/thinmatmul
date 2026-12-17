import MeshJoin
/-! Pass a finite choice of held axes and actual integer reserves to
the three passes. The real shape and all inequalities are proof data. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch (Shapes batches Job Dots)
open MultiState (rootX Leg)
open Population (ell r)
open SingleRun (loan)
open ThinMatmul.Shape (gain)
open ThinMatmul.Aspect.Scale
variable {n d C : ℕ} {s : Size}

def assemble (start : Start) (step : Pass) (hk : 150001 ≤ C) (pos : 0 < s.c)
    (tiny : (4*loan 300000 n)^3 ≤ n^2) (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)
    (hu : d ≤ n^5) (bound : ∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i)
    (z : Leg → ℝ) (ez : z = ThinMatmul.Shape.z s.a s.b s.c)
    (w : Choice) (bal : Balanced z w (pairs n))
    (L : ℕ → Dots) (eL : ∀ m, Used n d m → L m = principal n d m z) :
    Itinerary s C (C+150000) n d := by
  have hn' : 257 ≤ n := by omega

  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have hb := pos.trans_le s.cb
  have ha := hb.trans_le s.ba

  have law : Gains.Law Aspect.Splits.axes z := ez.symm ▸ ThinMatmul.Shape.z_law ha hb pos
  let ⟨y,r',plan⟩ := start w n
  have upper := plan.property.1
  let a : Plays n d := ⟨⟨w⟩,⟨w⟩,⟨w⟩⟩
  have ok (m : ℕ) : Stable z (⟨w⟩ : Table m n) := ⟨law,bal,by rw [ez];exact bound⟩
  let ⟨ts,us,vs,G,H⟩ := combine step a hn' hd nd (ok _) (ok _) (ok _) L eL plan.val
    (y:=y) (r:=r') (plan.property.2 _) (plan.property.2 _) (plan.property.2 _)
  have al := H.property.1
  have bl := H.property.2.1
  have cl := H.property.2.2.1
  have eq := H.property.2.2.2.1
  have totals := a.three_counts hn' hd hu
  have funds (i : Leg) :
      0 < Loan.roll n (capital C d) (ts++us++vs) (index i) ∧
      |Real.logb 2 (Loan.roll n (capital C d) (ts++us++vs) (index i):ℝ) -
        2*n*d*gain s.a s.b s.c i| ≤ ((C+150000:ℕ):ℝ)*d := by
    rw [show 2*(n:ℝ)*d*gain s.a s.b s.c i = 2*gain s.a s.b s.c i*n*d by ring]
    push_cast
    subst z
    exact Aspect.Splits.funds hn' hu hd hk tiny a (ok _) (ok _) (ok _) al bl cl i
      (ThinMatmul.Shape.gain_lt_one ha hb pos i).le

  refine ⟨ts++us++vs,fun _ => rootX y r',G,H.val,?_,?_,H.property.2.2.2.2.1,?_,?_,?_,?_,?_,
    H.property.2.2.2.2.2,?_,?_,?_⟩
  · intro i
    simp [GroupSize.Exact,rootX]
    omega
  · intro i
    simp only [MultiState.Shape.need,rootX]
    omega
  · rw [eq]
    exact fun _ h => a.group_size hn' hd hu h
  · rw [eq]
    exact fun _ h => (a.each hn' hd hu h).1
  · rw [eq]; exact totals.2.1
  · rw [eq]; exact totals.1
  · rw [eq]; exact totals.2.2.2
  · rw [eq]; exact issued a hk hn' hd hu
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).1]
  · intro i
    obtain ⟨pos,b⟩ := funds i
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast pos)).mp
    linarith only [(abs_le.mp b).2]

end ThinMatmul.Aspect.Splits.Mesh
