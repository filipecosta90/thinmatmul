import GradeLaw
import VectorCost
import IntegralAlgebra
import StoppedInput
import ThinMatmul.PowerIdentity
import ThinMatmul.SparsePorts

/-!
# A single three-leg program before taking powers

There are no lists, vector networks or powered coefficient identities
in the input. The input tracks the sparse programs in the localization,
their common slots and the one-factor estimates of Appendices F and G.
-/
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers Layer WindowPower WeightedScan RealScores
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList Transpose
open PowerDigits (wire block)
noncomputable section
variable {n q d t I x y k C m : ℕ}

private theorem duration_bound {S : Type} (bs : List (Band S ℝ)) (l : ℕ)
    (last : ∀ b ∈ bs, b.hi ≤ l) : visits bs ≤ budget bs * (l+1) := by
  induction bs with
  | nil => simp [visits,WindowPower.budget]
  | cons b bs ih =>
    have head : b.duration ≤ b.τ * (l+1) := by
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ b.positive)
      have h := last b List.mem_cons_self
      unfold Band.duration
      omega
    simp only [visits,WindowPower.budget,List.map_cons,List.sum_cons,add_mul]
    exact Nat.add_le_add head (ih fun z hz => last z (List.mem_cons_of_mem _ hz))

theorem visit_bound {S : Type} {l : ℕ} (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (bs : List (Band S ℝ)) (last : ∀ b ∈ bs, b.hi ≤ l)
    (steps : l ≤ n^C) (weight : budget bs*Population.ell n ≤ C*n) :
    visits bs ≤ n^(3*C+2) := by
  have small := (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans weight
  have p : 0 < n := by omega
  have pos := Nat.pow_pos p (n:=C)
  calc
    _ ≤ budget bs*(l+1) := duration_bound bs l last
    _ ≤ C*n*(2*n^C) := Nat.mul_le_mul small (by omega)
    _ = (2*C)*n*n^C := by ring
    _ ≤ n*n*n^C := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ ≤ _ := by
      rw [← sq,← pow_add]
      exact Nat.pow_le_pow_right p (by omega)

-- Keep the grade budget explicit until the stopping argument needs
-- its sharp value. This lets the same identities certify larger budgets.
structure Seed (n d I x y k C m : ℕ) (W : ℕ := C*n)
    (padLimit : ℝ := Real.exp ((C:ℝ)*Φ n)) where
  hm : 0 < m
  J : Type
  S : Type
  U : Type
  V : Type
  [dj : DecidableEq J]
  [ds : DecidableEq S]
  [du : DecidableEq U]
  [dv : DecidableEq V]
  r : ℕ
  P : ℕ
  Q : ℕ
  B : ℕ
  D : ℕ
  layout : Unpadded.Layout J S
  rightSlots : Schedule U
  outputSlots : Schedule V
  right_nd : rightSlots.entries.Nodup
  output_nd : outputSlots.entries.Nodup
  X : StepList hm S P
  Y : StepList hm U Q
  Z : StepList hm V B
  key : J → Option (Input I x y)
  loadY : Input I y k → U
  loadZ : Input I x k → V
  ports : Fin r → S × U × V
  valid : ∀ (i : Input I x y) (j : Input I y k) (o : Input I x k),
    contraction ((List.finRange r).map ports)
      (Layer.run (raw X) ((extension hm).h.map ∘ PowerDigits.start layout key i))
      (Layer.run (raw Y) ((extension hm).h.map ∘ basis (loadY j)))
      (Layer.run (raw Z) ((extension hm).h.map ∘ basis (loadZ o))) =
        (extension hm).h.map ((tower m).D.embed ((Target I x y k).coeff i j o))
  bands : List (Band S ℝ)
  covers : Covered (raw X) bands
  last : ∀ b ∈ bands, b.hi ≤ X.length
  pad : layout.slots.size ≤ layout.orig.size*D
  fits : layout.orig.size ≤ I*(x*y)
  growth : (D:ℝ) ≤ padLimit
  positive : 1 ≤ D
  grades : ∀ b ∈ bands, GradeLaw n d C b layout.slots.entries
  fan : P ≤ n^C
  steps : X.length ≤ n^C
  weight : budget bands*Population.ell n ≤ W
  size : (r:ℝ) ≤ area I x y * factor C d
  work : ((I*(y*k)+Sparse.vectorCost rightSlots Q Y.length:ℕ):ℝ) +
    ((r+Sparse.vectorCost outputSlots B Z.length:ℕ):ℝ) ≤ area I x y * factor C d

attribute [instance] Seed.dj Seed.ds Seed.du Seed.dv

namespace Seed
section
variable {W : ℕ} {padLimit : ℝ} (a : Seed n d I x y k C m W padLimit)

def slot (w : Fin a.r) := (a.ports w).1
def right (w : Fin a.r) (j : Input I y k) :=
  Layer.run (cleared a.Y) (basis (a.loadY j)) (a.ports w).2.1
def output (o : Input I x k) (w : Fin a.r) :=
  Layer.run (cleared a.Z) (basis (a.loadZ o)) (a.ports w).2.2

theorem single (i : Input I x y) (j : Input I y k) (o : Input I x k) :
    PowerDigits.single a.layout (cleared a.X) a.key a.slot a.right a.output i j o =
      (tower m).D.embed (((m^total a.X a.Y a.Z:ℕ):ℤ)*(Target I x y k).coeff i j o) := by
  have law := contract a.hm a.X a.Y a.Z _ _ _ _ _ (a.valid i j o)
  unfold contraction GradedExpansion.Plan.sumOn at law
  rw [List.map_map] at law
  exact law

theorem powered (t : ℕ) (i : Input (I^t) (x^t) (y^t))
    (j : Input (I^t) (y^t) (k^t)) (o : Input (I^t) (x^t) (k^t)) :
    PowerDigits.many a.layout (cleared a.X) a.key a.slot a.right a.output t i j o =
    (tower m).D.embed (((m^(total a.X a.Y a.Z*t):ℕ):ℤ) *
      (Target (I^t) (x^t) (y^t) (k^t)).coeff i j o) := by
  rw [pow_mul,Nat.cast_pow (m^_)]
  exact PowerDigits.identity _ _ _ _ _ _ _ (tower m).D.embed_one (tower m).D.mul _
    a.single t i j o

def wiring (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :
    StoppedList.Ports a.J a.S (E m) (I^t) (x^t) (y^t) (k^t) (a.r^t) t where
  slot := PowerDigits.slots a.slot t
  key := PowerDigits.keys a.key t
  dummy := dummy
  right := PowerDigits.tensor (wire a.r) (block I y k) a.right t
  output w o := PowerDigits.tensor (block I x k) (wire a.r) a.output t o w


end

variable (a : Seed n d I x y k C m)
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

open BoundedBank (Allowed)

/-- This step has no coefficient-growth penalty. Every scale gate is
inherited from one of the three cleared sparse programs. -/
theorem prepare (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ cleared a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ cleared a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ cleared a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    ∃ L : Stage (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2),
    (∀ f ∈ L.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2) ∧
    Allowed vec L.right.gates ∧ Allowed vec L.decode.gates ∧
    L.formula.multiple (tower m).D.embed ((m^(total a.X a.Y a.Z*t):ℕ):ℤ) := by
  classical
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    (cleared a.Y) a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    (cleared a.Z) a.loadZ (fun w => (a.ports w).2.2)
  obtain ⟨V,vbill,cleanV,rv⟩ := PowerDigits.network_allowed (wire a.r) (block I y k) a.right R
    (Sparse.allowed vec a.rightSlots false _ hy)
    (Sparse.forward _ _ _ _ _ _ _) t
  obtain ⟨W,wbill,cleanW,rw⟩ := PowerDigits.network_allowed (block I x k) (wire a.r) a.output Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  have rlim : R.cost ≤ I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length := by
    have b := Sparse.vector_cost (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
      (cleared a.Y) a.loadY (fun w => (a.ports w).2.1)
    simpa only [R,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size,
      cleared,List.length_map] using b
  have zlim : Z.transpose.cost ≤ a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length := by
    have b := Sparse.reverse_cost (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
      (cleared a.Z) a.loadZ (fun w => (a.ports w).2.2)
    simpa only [Z,cleared,List.length_map] using b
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
  have length : (cleared a.X).length = a.X.length := by simp [cleared]
  obtain ⟨upper,cap,moment⟩ := grade_estimates hn (p.large.trans p.shapes.1)
    a.layout.slots a.bands a.grades
  let L : Stage (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2) :=
    { J := a.J, S := a.S, r := a.r^t, P := a.P, D := a.D, R := factor C (Φ n)*Stage.rate n d
      layout := a.layout, fs := cleared a.X, bands := a.bands, ports := a.wiring t dummy
      covers := grade a.X _ a.covers
      last := fun b hb => (a.last b hb).trans_eq length.symm
      pad := a.pad
      fits := by simpa only [mul_pow] using Nat.pow_le_pow_left a.fits t
      growth := a.growth.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)))
      positive := a.positive, upper := upper, cap := cap, moment := moment
      fan := a.fan.trans hpow, depth := length.trans_le (a.steps.trans hpow)
      poly := by
        rw [length]
        refine (Nat.mul_le_mul a.steps a.fan).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right p.positive.1 (by omega)
      tests := visit_bound hn hc a.bands a.last a.steps a.weight
      scores := mul_le_mul_of_nonneg_right (raise_cost hreal _)
        (by unfold Stage.rate; positivity)
      weight := a.weight.trans (Nat.mul_le_mul_right _ (by omega))
      size := count, right := V, decode := W, right_ok := rv, decode_ok := rw, vector := work }
  exact ⟨L,hx,cleanV,cleanW,fun i _ j _ o _ =>
    (L.expanded i j o).trans (a.powered t i j o)⟩

include a in
theorem compile (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Shape n d I x y k C) :
    ∃ f : IntegralList.Cleared.{0} (Target (I^t) (x^t) (y^t) (k^t)) m, letI := f.ring
      Costs n q (allowance (3*C+2)) f.list := by
  obtain ⟨L,_,_,_,ok⟩ := a.prepare hn hc p s.toFits (fun _ => True) (fun _ => True)
    (by intros; trivial) (by intros; trivial) (by intros; trivial)
  let f := package (N:=total a.X a.Y a.Z*t) a.hm L.formula ok
  exact ⟨f,L.costs hn hc p⟩

end Seed
end
end ThinMatmul.BudgetTransfer
