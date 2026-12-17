import MeshLayoutChain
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

theorem assemble_clean (start : Start) (step : Pass) (hk : 150001 ≤ C) (pos : 0 < s.c)
    (tiny : (4*loan 300000 n)^3 ≤ n^2) (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)
    (hu : d ≤ n^5) (bound : ∀ i, 1/(18*√(n:ℝ)) ≤ gain s.a s.b s.c i)
    (z : Leg → ℝ) (ez : z = ThinMatmul.Shape.z s.a s.b s.c)
    (w : Choice) (bal : Balanced z w (pairs n))
    (L : ℕ → Dots) (eL : ∀ m, Used n d m → L m = principal n d m z) :
    Aspect.Mesh.Matching.clean
      (assemble start step hk pos tiny hn hd hu bound z ez w bal L eL).ts := by
  have hn' : 257 ≤ n := by omega

  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have hb := pos.trans_le s.cb
  have ha := hb.trans_le s.ba

  have law : Gains.Law Aspect.Splits.axes z := ez.symm ▸ ThinMatmul.Shape.z_law ha hb pos
  let y := (start w n).1
  let r' := (start w n).2.1
  let plan := (start w n).2.2
  let a : Plays n d := ⟨⟨w⟩,⟨w⟩,⟨w⟩⟩
  have ok (m : ℕ) : Stable z (⟨w⟩ : Table m n) := ⟨law,bal,by rw [ez];exact bound⟩
  let package := combine step a hn' hd nd (ok _) (ok _) (ok _) L eL plan.val
    (y:=y) (r:=r') (plan.property.2 _) (plan.property.2 _) (plan.property.2 _)
  let H := package.2.2.2.2
  have al := H.property.1
  have bl := H.property.2.1
  have cl := H.property.2.2.1
  have done := Aspect.Mesh.Matching.aligned_three al bl cl
  exact done


variable {a b c : ℕ}

theorem assembled (g : Guard a b c n d) : Aspect.Mesh.Matching.clean (emit a b c n d g).ts := by
  unfold emit
  dsimp only
  apply assemble_clean

theorem emitted_bill (g : Guard a b c n d) :
    let p := emit a b c n d g
    Aspect.Mesh.Matching.paid p.route * (n+2*d+16)^2 ≤
      Aspect.Mesh.layoutFee p g.big (by rw [ShortListScale.Φ,BlockVariance.sigma,←Nat.mul_assoc]; exact g.many) :=
  Aspect.Mesh.Matching.included _ _ _ (assembled g)

theorem decoded_bill {o : Output a b c n d} (e : decode a b c n d = some o) :
    Aspect.Mesh.Matching.paid o.path.route * (n+2*d+16)^2 ≤
      Aspect.Mesh.layoutFee o.path o.guard.big
        (by rw [ShortListScale.Φ,BlockVariance.sigma,←Nat.mul_assoc]; exact o.guard.many) := by
  apply Aspect.Mesh.Matching.included
  rw [(decode_exact o).mp e]
  exact assembled _

end ThinMatmul.Aspect.Splits.Mesh
