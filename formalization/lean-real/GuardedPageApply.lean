import GuardedPageCode
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ N C L d q u v h w i t : ℕ}

def onRow (D : Flat.Entry n) (cert : ∃ ρ, D.Valid i C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (par : WideList.Parameters n (Φ n) q t i)
    (a b u v : ℕ) (tail : Unit → Option (Output h w d)) : Option (Output a b (d+1)) :=
  if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*D.x^t*u ∧ b ≤ w*D.y^t*v then
    let g := Flat.actual D cert hn hc par
    have fits := cert.choose_spec.fits
    have body : BudgetTransfer.Fits (D.I^t) (D.x^t) (D.y^t) (D.k^t) :=
      ⟨pow_pos fits.copies _,pow_pos fits.nonempty _,le_min
        (Nat.pow_le_pow_left (le_min_iff.mp fits.fits).1 _)
        (Nat.pow_le_pow_left (le_min_iff.mp fits.fits).2 _)⟩
    (tail ()).map fun f => push (C:=C) f g body a b u v good
  else none

def usePages (p : Shelf n N C L) (t : Runtime d) : Runtime (d+1) :=
  fun a b xs => match xs with
  | [] => none
  | (q,u,v,h,w)::rest =>
    if large : Φ n ≤ q then
      if ok : n*q ≤ (8*N).log2 then
        have z := p.property.choose_spec
        let r := p.val.table.read (Flat.selected z.large q large ok)
        have cert : ∃ ρ, r.Valid (Flat.Book.select z.large q large).val.val C L ρ :=
          ⟨_,(p.val.fetch z q large ok).property⟩
        onRow r cert z.large z.time (t:=ScanCost.cutoff q (n^5))
          (parameters z.large large) a b u v (fun _ => t h w rest)
      else none
    else none

end ThinMatmul.Cascade.Compile.Guarded
