import StraightStopped

/-! Clear all three sparse programs, power the two vector maps and retain
a rational copy of every test used on the first map. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open PowerDigits (wire block)
open Aspect.Scale (eraseSteps charges)
open BoundedBank (Allowed)
variable {n q d t I x y k C m : ℕ}

def rationalCap (n d C : ℕ) : ℚ := (2:ℚ)^(C*(n*BlockVariance.sigma n))*ratio n d

theorem rationalCap_eq (n d C : ℕ) :
    (rationalCap n d C:ℝ) = factor C (Φ n)*Stage.rate n d := by
  simp only [rationalCap,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,ratio_eq,factor,Φ]
  rw [← Nat.cast_mul,Real.rpow_natCast]

namespace Seed
variable (a : Seed n d I x y k C m)
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
def slotCode (w : Fin a.r) := (a.ports w).1
def rightCode (w : Fin a.r) (j : Input I y k) :=
  Layer.run (eraseSteps a.Y) (basis (a.loadY j)) (a.ports w).2.1
def outputCode (o : Input I x k) (w : Fin a.r) :=
  Layer.run (eraseSteps a.Z) (basis (a.loadZ o)) (a.ports w).2.2

def wiringCode (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :
    StoppedList.Ports a.J a.S (E m) (I^t) (x^t) (y^t) (k^t) (a.r^t) t where
  slot := PowerDigits.slots a.slotCode t
  key := PowerDigits.keys a.key t
  dummy := dummy
  right := PowerDigits.tensor (wire a.r) (block I y k) a.rightCode t
  output w o := PowerDigits.tensor (block I x k) (wire a.r) a.outputCode t o w
/-- This step has no coefficient-growth penalty. Every scale gate is
inherited from one of the three cleared sparse programs. -/
def prepareCode (bs : List (Band a.S ℚ)) (agrees : a.bands = bs.map RationalStop.real) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ eraseSteps a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ eraseSteps a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ eraseSteps a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    {L : StoppedCode (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2) //
    (∀ f ∈ L.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2) ∧
    Allowed vec L.right.gates ∧ Allowed vec L.decode.gates ∧
    L.formula.multiple (tower m).D.embed ((m^(total a.X a.Y a.Z*t):ℕ):ℤ)} := by
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    (eraseSteps a.Y) a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    (eraseSteps a.Z) a.loadZ (fun w => (a.ports w).2.2)
  obtain ⟨V,vbill,cleanV,rv⟩ := PowerDigits.Compute.network_allowed (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy)
    (Sparse.forward _ _ _ _ _ _ _) t
  obtain ⟨W,wbill,cleanW,rw⟩ := PowerDigits.Compute.network_allowed (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  have rlim : R.cost ≤ I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length := by
    have b := Sparse.vector_cost (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
      (eraseSteps a.Y) a.loadY (fun w => (a.ports w).2.1)
    simpa only [R,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
      eraseSteps,List.length_map] using b
  have zlim : Z.transpose.cost ≤ a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length := by
    have b := Sparse.reverse_cost (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
      (eraseSteps a.Z) a.loadZ (fun w => (a.ports w).2.2)
    simpa only [Z,eraseSteps,List.length_map] using b
  obtain ⟨count,work⟩ := vector_cost (a:=V.cost) (b:=W.cost) p s a.size a.work
    (by
      change _ ≤ (if t=0 then 1 else t*R.cost*(max (GroupedRect.Combine.blocks I y k).size (Schedule.fin a.r).size)^(t-1)) at vbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at vbill ⊢
      exact vbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ rlim)))
    (by
      change _ ≤ (if t=0 then 1 else t*Z.transpose.cost*(max (Schedule.fin a.r).size (GroupedRect.Combine.blocks I x k).size)^(t-1)) at wbill
      simp [GroupedRect.Combine.blocks,p.positive.2.1.ne'] at wbill ⊢
      exact wbill.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ zlim)))
  have hpow : n^C ≤ n^(3*C+2) := Nat.pow_le_pow_right p.positive.1 (by omega)
  have hreal : (C:ℝ) ≤ ((3*C+2:ℕ):ℝ) := by exact_mod_cast (show C ≤ 3*C+2 by omega)
  obtain ⟨fx,fy⟩ := le_min_iff.mp s.fits
  let dummy : Input (I^t) (x^t) (y^t) :=
    (⟨0,pow_pos s.copies _⟩,⟨0,pow_pos (s.nonempty.trans_le fx) _⟩,
      ⟨0,pow_pos (s.nonempty.trans_le fy) _⟩)
  have length : (eraseSteps a.X).length = a.X.length := by simp [eraseSteps]
  obtain ⟨upper,cap,moment⟩ := grade_estimates hn (p.large.trans p.shapes.1)
    a.layout.slots a.bands a.grades
  let L : StoppedCode (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2) :=
    { J := a.J, S := a.S, r := a.r^t, P := a.P, D := a.D, R := rationalCap n d C
      layout := a.layout, fs := eraseSteps a.X, bands := bs, ports := a.wiringCode t dummy
      covers := by rw [← agrees]; exact grade a.X _ a.covers
      last := fun b hb => (a.last (RationalStop.real b)
        (agrees.symm ▸ List.mem_map_of_mem hb)).trans_eq length.symm
      pad := a.pad
      fits := by simpa only [mul_pow] using Nat.pow_le_pow_left a.fits t
      growth := a.growth.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)))
      positive := a.positive, upper := by
        apply (Rat.cast_le (K:=ℝ)).mp
        rw [ratio_eq,rationalCap_eq]
        exact upper
      cap := by
        rw [RationalStop.bounded_iff,ratio_eq,rationalCap_eq,← agrees]
        exact cap
      moment := by rw [← agrees]; exact moment
      fan := a.fan.trans hpow, depth := length.trans_le (a.steps.trans hpow)
      poly := by
        rw [length]
        refine (Nat.mul_le_mul a.steps a.fan).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right p.positive.1 (by omega)
      tests := by rw [← agrees]; exact visit_bound hn hc a.bands a.last a.steps a.weight
      scores := by
        rw [rationalCap_eq]
        exact mul_le_mul_of_nonneg_right (raise_cost hreal _)
          (by unfold Stage.rate; positivity)
      weight := by rw [← agrees]; exact a.weight.trans (Nat.mul_le_mul_right _ (by omega))
      size := count, right := V, decode := W, right_ok := rv, decode_ok := rw, vector := work }
  exact ⟨L,hx,cleanV,cleanW,fun i _ j _ o _ =>
    (L.expanded i j o).trans (a.powered t i j o)⟩

end Seed
end ThinMatmul.BudgetTransfer
