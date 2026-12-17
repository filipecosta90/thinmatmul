import VectorBranchResidue
import VectorBranchFamily

/-!
# Sparse columns from residue support

Use the same permutation of input coordinates as the full matrix,
omitting every zero edge. The number of nonzero entries in a row
depends only on the number of dot channels.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open IntegralLayers (Coeff Factor raw cleared exponent)
open MultiTensor (delta)
open Panel (total indices indices_cover)
open PackedHistory (Batch Active)
open BatchRestriction (Cell cells)
open Interpolate (prod Local)
noncomputable section
open Classical
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P B b p a c r n u v : ℕ} {hm : 0 < m} {X Y R : Type} {w : Batch}

namespace Circuit
variable {F : Y → X → K hm}

def sparseDigit (j : Y → X) (ys : X → List Y) (small : ∀ x, (ys x).length ≤ P)
    (f : Y → X → E m) : Factor (extension hm).h (m : E m) X P where
  exponent := 0
  rows x := {
    main := (x,Coeff.integral _ _ _ 0)
    extra := (ys x).map (fun i => (j i,Coeff.integral _ _ _ (f i x)))
    fit := by simpa using small x }

def sparse (j : Y → X) (inj : Function.Injective j) (ys : X → List Y)
    (nd : ∀ x, (ys x).Nodup) (all : ∀ y x, F y x ≠ 0 → y ∈ ys x) (small : ∀ x, (ys x).length ≤ P)
    (h : ∀ y x, Bound (2^b) (F y x)) : Circuit hm P b X Y F where
  entry := j
  inj := inj
  fs := [sparseDigit j ys small (fun y x => (h y x).choose)]
  bits := by
    intro z hz x e he
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp he with rfl|he
    · simp only [Factor.cleared,sparseDigit,IntegralLayers.coeffs,Coeff.integral,
        Lean.Grind.Semiring.mul_zero]
      exact Height.zero _ _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      simp only [Coeff.integral,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      exact (h i x).choose_spec.2
  scale := rfl
  correct := by
    intro y x
    let D := sparseDigit (hm:=hm) j ys small (fun y x => (h y x).choose)
    have step : Layer.applyStep D.raw (delta (j y)) x =
        total (ys x) (fun z => (extension hm).h.map (h z x).choose * delta (j y) (j z)) := by
      simp only [Layer.applyStep,Layer.Row.eval,Layer.Row.read,Factor.raw,IntegralLayers.coeffs,
        D,sparseDigit,Coeff.integral,(extension hm).h.zero,Lean.Grind.Semiring.zero_mul,
        GradedExpansion.Plan.sumOn,total,List.map_map]
      rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
      rfl
    refine step.trans ?_
    by_cases hy : y ∈ ys x
    · refine Eq.trans ?_ (MultiTerminal.reverse_pick (ys x) (nd x) y hy (fun z => F z x))
      exact Panel.total_congr _ fun z _ => congrArg₂ (· * ·) (h z x).choose_spec.1
        (by simp [delta,inj.eq_iff,eq_comm])
    · rw [show F y x = 0 from Classical.byContradiction (fun e => hy (all y x e))]
      refine Eq.trans ?_ (Panel.total_zero (ys x))
      apply Panel.total_congr
      intro z hz
      have ne : y ≠ z := fun e => hy (e ▸ hz)
      simp [delta,inj.eq_iff,ne,Lean.Grind.Semiring.mul_zero]

end Circuit

namespace Fork
variable [DecidableEq R]

theorem narrow (A : Active R w) (count : (p+2)*u+v = (p+1)*n)
    (size : (p+1)*r = u+v) (small : (p+3)*(p+1) ≤ P)
    (M : Fin 4 → Local (p+2) → Cell p n → K hm)
    (height : ∀ l y i, Bound (2^B) (M l y i))
    (off : ∀ (y : Digit p u v) (x : Cell p n), M (label y) (address y) x ≠ 0 →
      Residue.position y % r = x.2.val % r) :
    Small hm P B w.s (fun (y : Child p u v A) (x : On (indices (cells p n) w.s)) =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x.val i))) := by
  let j : Digit p u v ≃ Cell p n := Fintype.equivOfCardEq (by simp [Digit,Cell,count])
  let ys := fun x => (Finset.univ.filter (fun y : Digit p u v => M (label y) (address y) x ≠ 0)).toList
  have room (x) : (ys x).length ≤ P := by
    rw [show (ys x).length = _ from Finset.length_toList _]
    exact le_trans (Residue.count (t:=x.2.val%r) size _ (fun y => off y x)) small
  let C := Circuit.sparse j j.injective ys (fun _ => Finset.nodup_toList _)
    (fun y x h => by simpa [ys] using h) room
    (F:=fun t x => M (label t) (address t) x) (fun _ _ => height ..)
  let D := (C.power w.s).input code code_inj
    (F':=fun (y : Child p u v A) x =>
      prod (fun i => M (A.labels y.1 i) (y.2.val.1 i,y.2.val.2 i) (x i)))
    (by intro y x; simp only [label_code,address_code])
  refine ⟨D.output (full (indices_cover _)) (fun _ _ => rfl),?_⟩
  simp only [Circuit.output,List.length_map]
  change (C.power w.s).fs.length ≤ w.s
  rw [Circuit.power_length]
  exact (Nat.mul_one _).le

theorem sparse (A : Active R w) (size : (p+1)*r = b+c+a)
    (small : (p+3)*(p+1) ≤ P) (height : 2*(p+1) ≤ 2^B) :
    Family P B w.s (PackedBranch.forks (BinarySplit.laws (K hm) size) A) := by
  refine ⟨Fan.unique (X:=Interpolate.Digits w.s (a+1)),Fan.all ?_,Fan.all ?_⟩
  · have cnt : (p+2)*b+(c+a) = (p+1)*(b+r) := by
      rw [Nat.mul_add (p+1),size]; ring
    exact narrow A cnt (by omega : (p+1)*r = b+(c+a)) small (BinarySplit.inputMap a b c r)
      (fun _ _ _ => (Bound.input ..).weaken (by omega)) Residue.input
  · have cnt : (p+2)*(b+a)+c = (p+1)*(b+r+a) := by
      rw [Nat.mul_add (p+1),Nat.mul_add (p+1),size]; ring
    exact narrow A cnt (by omega : (p+1)*r = (b+a)+c) small (BinarySplit.outputMap a b c r)
      (fun _ _ _ => (Bound.output ..).weaken height) Residue.output

end Fork
end
end ThinMatmul.IntegralAlgebra.VectorBranch
