import TiltFactoryPolicy
import TiltFactoryTotal

/-! Pay for saturation, gain comparisons and all visits once per candidate
station, including trials rejected at a different station. -/
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 6200
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale
open BudgetTransfer.Flat.Tilt.Balance (prepare prepare_bound charge_poly)
variable {n L t q N M : ℕ}

def orientation (j : Flat.Aspect n t) (M q : ℕ) : ℕ :=
  if Φ n ≤ q then (prepare n j.val M (depth n q)).fee else 0

theorem orientation_le (hn : 513 ≤ n) (j : Flat.Aspect n t) (hm : M^2 ≤ n)
    (guard : 2^(n*q) ≤ N) : orientation j M q ≤ Flat.Tilt.Balance.charge N := by
  unfold orientation
  split
  next hq =>
    have p := parameters hn hq
    exact prepare_bound ⟨hn,Nat.le_of_lt_succ j.val.isLt,hq,guard⟩ hm
      (p.large.trans p.shapes.1) (Flat.selected_le hn hq)
  next => exact Nat.zero_le _

def policyCharge : Charge t L := fun _ M _ s _ _ xs => match xs with
  | x::y::z::_ => orientation s.1 M x.1 + orientation s.2.1 0 y.1 + orientation s.2.2 0 z.1
  | _ => 0

def policyLimit (N : ℕ) := let w := Flat.Tilt.Balance.charge (8*N); w+w+w

theorem policyLimit_poly : Poly policyLimit :=
  let p := charge_poly ((Poly.constant 8).mul Poly.linear)
  (p.add p).add p

theorem policyCharge_controlled : Controlled (t:=t) (L:=L) policyCharge policyLimit := by
  intro n u v g M hm s a b _ _ xs mem
  have hi : 2^([u,v].length+1)*(a*b) ≤ 8*(a*b) := le_rfl
  obtain ⟨q,i,j,k,l,ys,rfl,g₁,_,_,_,_,my,ey⟩ := unroll mem hi
  obtain ⟨r,h,x,y,z,zs,rfl,g₂,_,_,_,_,mz,ez⟩ := unroll my ey
  obtain ⟨p,c,d,e,f,ws,rfl,g₃,_,_,_,_,_,_⟩ := unroll mz ez
  exact Nat.add_le_add (Nat.add_le_add (orientation_le g.top.large s.1 hm g₁)
    (orientation_le g.middle.large s.2.1 (M:=0) (by simp) g₂))
    (orientation_le g.bottom.large s.2.2 (M:=0) (by simp) g₃)

theorem policyCharge_total (g : Engine t L) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    total policyCharge g a b ≤ bill policyLimit (a*b) :=
  total_le policyCharge_controlled g ha hb

theorem policyCharge_poly : Poly (bill policyLimit) := bill_poly policyLimit_poly

end ThinMatmul.Cascade.Compile.Guarded.First
