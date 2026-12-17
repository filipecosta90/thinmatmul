import TiltTight
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Straight
open WordRAM.Flat (growth group_cap scalar_bill)
open ScanCost (cutoff cutoff_le_iff)
variable {M n q d N a b u v h w L D : ℕ} {ρ A : ℝ}
set_option maxHeartbeats 800000
set_option exponentiation.threshold 262144

theorem append_work (p : Compile.Output h w d) (g : Tilting n q M L ρ A)
    (ok : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*g.F.x*u ∧ b ≤ w*g.F.y*v)
    (small : Small g u v D N ok.1) :
    (attach p g a b u v ok).plan.emit.P.work ≤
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

open WordRAM.Flat (extract)
variable {ns : List ℕ}

def Issued (g : Lookup n M L ρ A) :=
  ∀ q (large : Φ n ≤ q) u v (room : q ≤ u*v),
    let B := ((g q large).batch u v room).val
    stored B.first ∧ stored B.right ∧ stored B.decode

theorem add_stage (hn : 0 < n) (hm : M^2 ≤ n) (deg : Degree n L (2+2*A) (D*n)) (g : Lookup n M L ρ A)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (pos : 0 ≤ A) (write : Issued g)
    {f : Runtime ns.length} (prev : Safe D ns f) : Safe D (n::ns) (run g f) := by
  intro m N a b xs p hit large ha hb eq
  obtain ⟨q,u,v,h,w,rest,rfl,pq,pu,pv,ph,pw,mem,amp⟩ := unroll hit large
  simp only [run] at eq
  split at eq
  · next many =>
    split at eq
    · next good =>
      obtain ⟨v₀,hv₀,rfl⟩ := Option.map_eq_some_iff.mp eq
      obtain ⟨work,size⟩ := prev mem amp ph pw hv₀
      obtain ⟨copies,bound⟩ := bounded (g q many) deg hn hm lo hi pos many pq pu pv good.1
      constructor
      · have step := append_work v₀ (g _ many) good bound
        exact step.trans ((Nat.mul_le_mul_left _ work).trans_eq (by
          unfold Compile.envelope; rw [List.length_cons,pow_succ' _ ns.length]
          exact (mul_assoc ..).symm))
      · obtain ⟨_,⟨x,y⟩,⟨i,j,k⟩,⟨e,t⟩,r,s,z⟩ := bound
        have fr := footprint (B:=((g q many).batch u v good.1).val)
          (write _ many u v good.1) copies i j k t e x y r s z
        conv_rhs => rw [List.length_cons,disk]
        exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) fr) size
    · contradiction
  · contradiction


end ThinMatmul.Cascade.Compile.Guarded.First

