import BorderHarvest

/-! Arbitrary finite concatenations of groups, with a root exchange
allowed at each group boundary. The start charges both the root and
the three dots, and the finish needs only the probability of the
selected terminal keys, their dimensions and an outer formula. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ThinMatmul.Border
universe u
variable {K : Type u} [Field K] {I : Type}
variable {F r a b c d e f q t : ℕ} {A m τ δ ε σ : ℝ}

theorem Stack.post (U : Stack I) (P Q : I → Tensor K)
    (h : ∀ i ∈ U.keys, Deg (P i) (Q i)) : Deg (U.full P) (U.full Q) :=
  Deg.mapList _ _ _ (fun i hi => (trim (h i hi) (fun _ => le_rfl)).keep _)

inductive Route (F : ℕ) (τ δ : ℝ) : ℕ → ℝ → ℝ → ℕ →
    {I : Type} → Law I → (I → Tensor K) → Prop
  | begin {x y : ℕ} {T : Tensor K} {V : Box} (n : ℕ) (p : ℝ)
      (root : Ranked x T) (dot : Ranked y (matrix K V)) :
      Route F τ δ (x*y*n) (n*p) n 0 (Law.start V n p) (fun _ => T)
  | move {r s H B t : ℕ} {A m c : ℝ} {I : Type} {L : Law I} {P : I → Tensor K}
      (prior : Route F τ δ r A m t L P) (w : Wave s I) (R : Tensor K)
      (entry : ∀ i ∈ L.U.keys, Deg (P i) (w.first R i))
      (fit : w.Fits L F H B c)
      (tail : ∀ i ∈ L.U.keys, 1 - (δ - (3*((F:ℝ)*B+1)^3)*τ) ≤
        totalWeight ((w.S i).selected (w.keep i)) (w.S i).prob) :
      Route F τ δ r A m (t+1) (w.next L F H B τ c) (w.last R)

namespace Route
variable {L : Law I} {P : I → Tensor K}
variable (h : Route F τ δ r A m t L P)
include h

theorem ranked : Ranked r (L.U.full P) := by
  induction h with
  | begin n p root dot => exact (root.start dot n).transfer (Deg.extend _)
  | move _ w R entry fit _ ih =>
    exact ih.transfer ((Stack.post _ _ _ entry).trans (fit.play R _))

theorem sound (low : 0 ≤ τ) (nn : 0 ≤ δ) : L.Sound F t A m τ δ := by
  induction h with
  | begin => exact Law.initial ..
  | move _ _ _ _ fit tail ih => exact fit.step ih low nn tail

theorem finish (low : 0 ≤ τ) (nn : 0 ≤ δ)
    (take : I → Bool) (ha : 0 < a) (hb : 0 < b) (small : ε ≤ 1) (pos : 0 < σ)
    (one : ∀ i ∈ L.U.keys.filter take, AtOne (P i))
    (width : ∀ i ∈ L.U.keys.filter take, L.U.tiles a b i*c ≤ L.U.dots i 0)
    (x : ∀ i ∈ L.U.keys.filter take, (a:ℝ) ≤ ε*L.U.dots i 1)
    (y : ∀ i ∈ L.U.keys.filter take, (b:ℝ) ≤ ε*L.U.dots i 2)
    (cap : ∀ i ∈ L.U.keys.filter take, L.p i ≤ σ*L.U.dots i 1*L.U.dots i 2)
    (next : Ranked q (multiplication K d e f))
    (budget : σ*a*b*q ≤ (1-ε)^2*(A*((1-Grid.loss F)^11)^t*
      totalWeight (L.U.keys.filter take) L.mass)) :
    Ranked r (multiplication K (a*d) (b*e) (c*f)) := by
  have l := mul_le_mul_of_nonneg_left ((h.sound low nn).chosen take).1
    (sq_nonneg (1-ε))
  have enough := budget.trans (l.trans
    (L.U.quota take ha hb small pos.le L.p x y cap))
  have count : q ≤ L.U.blocks take a b := by
    exact_mod_cast le_of_mul_le_mul_left enough (by positivity)
  exact L.U.cleaned take P h.ranked one width next count

end Route
end ThinMatmul.Border
