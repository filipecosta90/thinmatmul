import BorderFlow
import BorderRatio

/-! Aggregate the sharp area estimate before charging the optional
copy discount. Passive factors only multiply the unit price on X. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ThinMatmul.Border
variable {I J : Type} [DecidableEq J] {s F : ℕ}
variable {g : Group s I J} {U : Stack I} {V : Stack J} {p : I → ℝ} {q : J → ℝ}
namespace Group

def unitCost (carry : ℝ) (r : ℕ) (v : Box) := carry*r*v 1*v 2

structure Measured (g : Group s I J) (U : Stack I) (V : Stack J) (F : ℕ)
    (p : I → ℝ) (q : J → ℝ) : Prop where
  scale : 4 ≤ F
  copies : ∀ j ∈ V.keys, V.count j = g.total U j
  edgeData : ∀ z ∈ g.edges U, g.key z ∈ V.keys →
    ∃ (H : ℕ) (t carry : ℝ), 0 ≤ carry ∧ F ≤ H ∧
      Grid.room F H (U.count z.1) ∧ g.H z.1 = repeated H ∧ g.L z.1 = Grid.span F H ∧
      (g.series z.1).Prescribed ∧
      (g.series z.1).Guard (U.dots z.1) z.2 F H t ∧
      V.dots (g.key z) = (fun i => Grid.rounded F (g.grow U z i)) ∧
      p z.1 = unitCost carry ((g.series z.1).span []) (U.dots z.1) ∧
      q (g.key z) = unitCost carry ((g.series z.1).span z.2) (V.dots (g.key z))

namespace Measured
variable (a : g.Measured U V F p q)
include a

theorem local_area (z : I × List Bool) (e : z ∈ g.edges U) (hit : g.key z ∈ V.keys) :
    (1-Grid.loss F)^11*g.weight (U.price p) z ≤ (g.number U z:ℝ)*q (g.key z) ∧
      (g.number U z:ℝ)*q (g.key z) ≤ (1+Grid.loss F)*g.weight (U.price p) z := by
  obtain ⟨H,t,c,pos,large,room,hH,hL,law,guard,eq,old,new⟩ := a.edgeData z e hit
  obtain ⟨lo,hi⟩ := guard.estimates large room law
  have l := mul_le_mul_of_nonneg_left lo pos
  have r := mul_le_mul_of_nonneg_left hi pos
  rw [new,eq]
  unfold number grow weight Stack.price
  rw [hH,hL,old]
  unfold Series.beforeArea Series.afterArea at l r
  unfold unitCost
  exact ⟨le_trans (le_of_eq (by ring)) (l.trans (le_of_eq (by ring))),
    le_trans (le_of_eq (by ring)) (r.trans (le_of_eq (by ring)))⟩

theorem area (j : J) (hj : j ∈ V.keys) :
    (1-Grid.loss F)^11*g.send U (U.price p) j ≤ V.price q j ∧
      V.price q j ≤ (1+Grid.loss F)*g.send U (U.price p) j := by
  rw [← factor,← factor,Stack.price,a.copies _ hj]
  constructor
  · apply lower
    intro z hz eq
    subst j
    unfold weight
    rw [mul_assoc]
    exact (a.local_area z hz hj).1
  apply upper
  intro z hz eq
  subst j
  unfold weight
  rw [mul_assoc]
  exact (a.local_area z hz hj).2

theorem legal_crop (z : I × List Bool) (e : z ∈ g.edges U) (hit : g.key z ∈ V.keys)
    (i : Fin 3) : V.dots (g.key z) i ≤ g.grow U z i := by
  obtain ⟨H,t,c,_,large,_,hH,hL,_,guard,eq,_⟩ := a.edgeData z e hit
  have fit : F ≤ g.grow U z i := by
    rw [grow,hH,hL]
    exact guard.delivery _ (Grid.span_pos a.scale large) i
  rw [eq]
  exact (Grid.bounds (Nat.cast_pos.mp guard.scale_pos) fit).2

theorem local_copies (z : I × List Bool) (e : z ∈ g.edges U) (hit : g.key z ∈ V.keys) :
    (1-Grid.loss F)^7*(U.count z.1:ℝ)*(g.series z.1).prob z.2 ≤ (F:ℝ)^2*g.number U z := by
  obtain ⟨H,t,c,_,large,room,hH,hL,_,guard,_⟩ := a.edgeData z e hit
  rw [number,hH,hL]
  exact guard.bundled large room

theorem count (j : J) (hj : j ∈ V.keys) :
    (1-Grid.loss F)^7*g.send U (fun i => (U.count i:ℝ)) j ≤ (F:ℝ)^2*V.count j := by
  have e := totalWeight.mono (bucket g.key j (g.edges U))
    (p:=fun z => (1-Grid.loss F)^7*g.weight (fun i => (U.count i:ℝ)) z)
    (q:=fun z => (F:ℝ)^2*(g.number U z:ℝ)) (fun z hz => by
      obtain ⟨hz,hjz⟩ := List.mem_filter.mp hz
      have hit := of_decide_eq_true hjz
      unfold weight
      rw [← mul_assoc]
      exact a.local_copies z hz (hit.symm ▸ hj))
  rw [totalWeight.factor,totalWeight.factor,totalWeight.naturals] at e
  rw [a.copies _ hj]
  exact e

theorem survives {j : J} (hj : j ∈ V.keys) {i : I} (hi : i ∈ U.keys) {τ : ℝ}
    (large : τ ≤ g.classMass i j) :
    (1-Grid.loss F)^7*U.count i*τ ≤ (F:ℝ)^2*V.count j := by
  have l := (mul_le_mul_of_nonneg_left large (Nat.cast_nonneg (α:=ℝ) (U.count i))).trans
    (g.over_key U hi j (p:=fun k => (U.count k:ℝ)) (fun _ _ => Nat.cast_nonneg _))
  have pos : 0 ≤ 1-Grid.loss F := by linarith [(Grid.range a.scale).2]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left l (pow_nonneg pos _)).trans (a.count j hj)
end Measured
end Group
end ThinMatmul.Border
