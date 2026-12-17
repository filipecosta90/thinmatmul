import TraceInput
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale Straight
open WordRAM.Flat (growth group_cap scalar_bill)
open ScanCost (cutoff cutoff_le_iff)
variable {n q d N a b u v h w L D : ℕ} {ρ A : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 262144

theorem append_work (p : Compile.Output h w d) (g : Realized n q L ρ A)
    (ok : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*g.F.x*u ∧ b ≤ w*g.F.y*v)
    (small : Small g u v D N ok.1) :
    (p.append g a b u v ok).plan.emit.P.work ≤
      growth*(limit D N)^4*p.plan.emit.P.work := by
  let P := p.plan.emit
  let _ := P.eq
  let f := g.valid.fits
  have hp := positive P.P P.ok ok.2.2.2.1 ok.2.2.2.2.1 p.pos
  let B := g.batch u v ok.1
  have hx := f.nonempty.trans_le (le_min_iff.mp f.fits).1
  obtain ⟨_,groups,gr,_,bill⟩ :=
    plug_spec P.P P.ok hp g.F.list g.valid.valid B.val B.property.1 B.property.2.1
      B.property.2.2.1 f.copies hx f.nonempty ok.2.1 ok.2.2.1 ok.2.2.2.2.2.1 ok.2.2.2.2.2.2
      (le_refl (p.k*g.F.k))
  have prod : P.P.products ≤ P.P.work := by unfold Bilinear.work;omega
  obtain ⟨one,⟨hu,hv⟩,⟨x,y,k⟩,⟨e,t⟩,c,r,z⟩ := small
  have size := group_cap (x:=g.F.x) (y:=g.F.y) (e:=g.F.e) (r:=g.F.t)
    (span_spec ok.2.1 ok.2.2.1).1 f.copies prod one x y e t gr
  have copies : cutoff P.P.products g.F.I ≤ P.P.work :=
    (cutoff_le_iff f.copies).mpr (prod.trans (Nat.le_mul_of_pos_right _ f.copies))
  exact scalar_bill one size copies hu hv x y k c r z bill

end ThinMatmul.Cascade.Compile
