import GuardedPage

/-! Search a list of finite blocks of rows. The guard precedes every
lookup. This implementation needs no source for omitted pages. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun IntegralPlain RunLoans
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
variable {n q C d t L : ℕ}

def actual (D : Entry n) (cert : ∃ ρ, D.Valid d C L ρ) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    IntegerCode n q (D.I^t) (D.x^t) (D.y^t) (D.k^t) (finalCost C) := by
  have h := cert.choose_spec
  have law : (∀ j, 0 < D.modulus j ∧ D.modulus j ≤ dim n) ∧
      ∀ (e : choices n → ℕ) (E : ℕ), (∀ j, e j ≤ E) →
        let c := Select.coefficients D.modulus e
        (∑ j, ((D.modulus j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*Population.ell n + 2*(commonBits n * E)) := by
    obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
    have w := order_code a hn (by simp) (roots p).1 (roots p).2
    rw [eq]
    exact ⟨fun j => ⟨(w.1 j).1,w.2.1 j⟩,w.2.2.2⟩
  let generated := fun j => (D.cell j).2.sourceCode hn hc p h.fits (law.1 j).2 (h.data j)
  obtain ⟨one,small⟩ := law.2 (fun j => (generated j).1.exponent) _ (fun j => (generated j).1.power)
  exact IntegerCode.assemble D.modulus generated law.1 one small hn p.many
    (le_min (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 _)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 _))

theorem actual_eq (D : Entry n) {ρ : ℝ} (h : D.Valid d C L ρ)
    (cert : ∃ ρ, D.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) :
    actual D cert hn hc p = D.integer h hn hc p := rfl

end ThinMatmul.BudgetTransfer.Flat

namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ N C L d q u v h w : ℕ}

abbrev Shelf (n N C L : ℕ) := {p : Flat.Pages n N // ∃ ρ : ℝ, p.Valid C L ρ}

def store (N : ℕ) (p : Station n C L) : Shelf n N C L :=
  ⟨Flat.truncate p.cat N,p.label,Flat.truncate_valid p.cat N⟩

def push {I x y k : ℕ} (p : Output h w d)
    (g : IntegerCode n q I x y k (finalCost C)) (body : BudgetTransfer.Fits I x y k)
    (a b u v : ℕ)
    (good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*x*u ∧ b ≤ w*y*v) :
    Output a b (d+1) :=
  let B := g.batch u v good.1
  let hk := body.nonempty
  ⟨p.k*k,Nat.mul_pos p.pos hk,
    .stage p.plan g.list B.val g.valid B.property.1 B.property.2.1 B.property.2.2.1
      body.copies (hk.trans_le (le_min_iff.mp body.fits).1) hk
      good.2.1 good.2.2.1 good.2.2.2.2.2.1 good.2.2.2.2.2.2
      good.2.2.2.1 good.2.2.2.2.1 p.pos⟩

end ThinMatmul.Cascade.Compile.Guarded
