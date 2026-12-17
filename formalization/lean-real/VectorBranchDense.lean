import VectorBranchLocal

/-!
# Tensor powers of small integral maps

Each local map fits in a single layer. Conjugating a layer by the
digit reindexing lets all words use the same map at the same time.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open IntegralLayers (Coeff Factor raw cleared exponent)
open MultiTensor (delta)
open Panel (total)
noncomputable section
open Classical
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P b : ℕ} {hm : 0 < m} {X Y Z S T : Type}

namespace Circuit
variable {F : Y → X → K hm} {G : Z → Y → K hm} {J : T → S → K hm}
   (c : Circuit hm P b X Y F)

@[simp] theorem eq_length {F' : Y → X → K hm} (h : ∀ y x, F y x = F' y x) :
    (c.eq h).fs.length = c.fs.length := rfl

@[simp] theorem input_length {F' : Z → X → K hm} (j : Z → Y) (inj : Function.Injective j)
    (h : ∀ z x, F (j z) x = F' z x) : (c.input j inj h).fs.length = c.fs.length := rfl

@[simp] theorem output_length {F' : Y → T → K hm} (e : X ≃ T)
    (h : ∀ y x, F y x = F' y (e x)) : (c.output e h).fs.length = c.fs.length :=
  List.length_map _

@[simp] theorem pair_length (g : Circuit hm P b S T J) :
    (c.pair g).fs.length = c.fs.length + g.fs.length := by simp [pair]

@[simp] theorem after_length (g : Circuit hm P b Y Z G) (ys : List Y)
    (nd : ys.Nodup) (all : ∀ y, y ∈ ys) :
    (c.after g ys nd all).fs.length = g.fs.length + c.fs.length := by simp [after]

def digit (j : Y → X) (ys : List Y) (small : ys.length ≤ P)
    (f : Y → X → E m) : Factor (extension hm).h (m : E m) X P where
  exponent := 0
  rows x := {
    main := (x,Coeff.integral _ _ _ 0)
    extra := ys.map (fun i => (j i,Coeff.integral _ _ _ (f i x)))
    fit := by simpa }

def dense (j : Y → X) (inj : Function.Injective j) (ys : List Y)
    (nd : ys.Nodup) (all : ∀ y, y ∈ ys) (small : ys.length ≤ P)
    (h : ∀ y x, Bound (2^b) (F y x)) : Circuit hm P b X Y F where
  entry := j
  inj := inj
  fs := [digit j ys small (fun y x => (h y x).choose)]
  bits := by
    intro z hz x e he
    obtain rfl := List.mem_singleton.mp hz
    rcases List.mem_cons.mp he with rfl|he
    · simp only [Factor.cleared,digit,IntegralLayers.coeffs,Coeff.integral,
        Lean.Grind.Semiring.mul_zero]
      exact Height.zero _ _
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      simp only [Coeff.integral,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
      exact (h i x).choose_spec.2
  scale := rfl
  correct := by
    intro y x
    let D := digit (hm:=hm) j ys small (fun y x => (h y x).choose)
    have step : Layer.applyStep D.raw (delta (j y)) x =
        total ys (fun z => (extension hm).h.map (h z x).choose * delta (j y) (j z)) := by
      simp only [Layer.applyStep,Layer.Row.eval,Layer.Row.read,Factor.raw,IntegralLayers.coeffs,
        D,digit,Coeff.integral,(extension hm).h.zero,Lean.Grind.Semiring.zero_mul,
        GradedExpansion.Plan.sumOn,total,List.map_map]
      rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
      rfl
    refine step.trans ?_
    refine Eq.trans ?_ (MultiTerminal.reverse_pick ys nd y (all y) (fun z => F z x))
    exact Panel.total_congr _ fun z _ => congrArg₂ (· * ·) (h z x).choose_spec.1
      (by simp [delta,inj.eq_iff,eq_comm])

def digits (X : Type) (s : ℕ) : (Fin (s+1) → X) ≃ X × (Fin s → X) where
  toFun f := (f 0,fun i => f i.succ)
  invFun t := Fin.cases t.1 t.2
  left_inv f := by funext i; cases i using Fin.cases <;> simp
  right_inv t := by simp

def power : (s : ℕ) → Circuit hm P b (Fin s → X) (Fin s → Y)
    (fun y x => Interpolate.prod (fun i => F (y i) (x i)))
  | 0 => (route hm P b (fun _ : Fin 0 → Y => (Fin.elim0 : Fin 0 → X))
      (fun _ _ _ => funext fun i => Fin.elim0 i)).eq (by
        intro y x
        have h : (Fin.elim0 : Fin 0 → X) = x := funext fun i => Fin.elim0 i
        simp [Interpolate.prod,delta,h])
  | s+1 => ((c.pair (power s)).input (digits Y s) (digits Y s).injective
      (F':=fun y x => F (y 0) x.1 * Interpolate.prod (fun i => F (y i.succ) (x.2 i)))
      (fun _ _ => rfl)).output (digits X s).symm (by
        intro y x
        simp [Interpolate.prod,List.ofFn_succ,digits])

@[simp] theorem power_length (s : ℕ) : (c.power s).fs.length = s*c.fs.length := by
  induction s with
  | zero => simp [power,route]
  | succ s ih => simp [power,output,input,pair,ih,Nat.succ_mul,Nat.add_comm]

end Circuit
end
end ThinMatmul.IntegralAlgebra.VectorBranch
