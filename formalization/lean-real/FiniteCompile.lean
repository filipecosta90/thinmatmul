import FiniteSeed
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

namespace Flat.Data
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
variable (a : Data I x y k m)
def wiringCode (t : ℕ) (dummy : Input (I^t) (x^t) (y^t)) :
    StoppedList.Ports (Fin a.j) (Fin a.s) (E m) (I^t) (x^t) (y^t) (k^t) (a.r^t) t where
  slot := PowerDigits.slots a.slotCode t
  key := PowerDigits.keys a.key t
  dummy := dummy
  right := PowerDigits.tensor (wire a.r) (block I y k) a.rightCode t
  output w o := PowerDigits.tensor (block I x k) (wire a.r) a.outputCode t o w
/-- This step has no coefficient-growth penalty. Every scale gate is
inherited from one of the three cleared sparse programs. -/
def prepareCode (h : a.Valid n d C) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (left vec : E m → Prop)
    (hx : ∀ f ∈ a.X, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2)
    (hy : ∀ f ∈ a.Y, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2)
    (hz : ∀ f ∈ a.Z, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, vec e.2) :
    {L : StoppedCode (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2) //
    (∀ f ∈ L.fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, left e.2) ∧
    Allowed vec L.right.gates ∧ Allowed vec L.decode.gates ∧
    L.formula.multiple (tower m).D.embed ((m^(a.exponent*t):ℕ):ℤ)} := by
  let R := Sparse.vector (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
    a.Y a.loadY (fun w => (a.ports w).2.1)
  let Z := Sparse.vector (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
    a.Z a.loadZ (fun w => (a.ports w).2.2)
  obtain ⟨V,vbill,cleanV,rv⟩ := PowerDigits.Compute.network_allowed (wire a.r) (block I y k) a.rightCode R
    (Sparse.allowed vec a.rightSlots false _ hy)
    (Sparse.forward _ _ _ _ _ _ _) t
  obtain ⟨W,wbill,cleanW,rw⟩ := PowerDigits.Compute.network_allowed (block I x k) (wire a.r) a.outputCode Z.transpose
    (PathBatch.trans_allowed Z (Sparse.allowed vec a.outputSlots false _ hz))
    (Sparse.reverse_leg _ _ _ _ _ _ _) t
  have rlim : R.cost ≤ I*(y*k)+Sparse.vectorCost a.rightSlots a.Q a.Y.length := by
    have b := Sparse.vector_cost (GroupedRect.Combine.blocks I y k) blocks_nd a.rightSlots a.right_nd
      a.Y a.loadY (fun w => (a.ports w).2.1)
    simpa only [R,GroupedRect.Combine.blocks,Schedule.size_pair,Schedule.size_fin,FiniteFormula.grid_size] using b
  have zlim : Z.transpose.cost ≤ a.r+Sparse.vectorCost a.outputSlots a.B a.Z.length := by
    have b := Sparse.reverse_cost (GroupedRect.Combine.blocks I x k) blocks_nd a.outputSlots a.output_nd
      a.Z a.loadZ (fun w => (a.ports w).2.2)
    exact b
  obtain ⟨count,work⟩ := vector_cost (a:=V.cost) (b:=W.cost) p s h.size h.work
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
  have length : a.X.length = a.X.length := rfl
  obtain ⟨upper,cap,moment⟩ := grade_estimates hn (p.large.trans p.shapes.1)
    a.layout.slots a.bands h.grades
  let L : StoppedCode (E m) n q d t (I^t) (x^t) (y^t) (k^t) (3*C+2) :=
    { J := (Fin a.j), S := (Fin a.s), r := a.r^t, P := a.P, D := a.D, R := rationalCap n d C
      layout := a.layout, fs := a.X, bands := a.bs, ports := a.wiringCode t dummy
      covers := h.covers
      last := fun b hb => (h.last (RationalStop.real b)
        (List.mem_map_of_mem hb)).trans_eq length.symm
      pad := h.pad
      fits := by simpa only [mul_pow] using Nat.pow_le_pow_left h.fits t
      growth := h.growth.trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hreal (Nat.cast_nonneg _)))
      positive := h.positive, upper := by
        apply (Rat.cast_le (K:=ℝ)).mp
        rw [ratio_eq,rationalCap_eq]
        exact upper
      cap := by
        rw [RationalStop.bounded_iff,ratio_eq,rationalCap_eq]
        exact cap
      moment := moment
      fan := h.fan.trans hpow, depth := length.trans_le (h.steps.trans hpow)
      poly := by
        refine (Nat.mul_le_mul h.steps h.fan).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right p.positive.1 (by omega)
      tests := visit_bound hn hc a.bands h.last h.steps h.weight
      scores := by
        rw [rationalCap_eq]
        exact mul_le_mul_of_nonneg_right (raise_cost hreal _)
          (by unfold Stage.rate; positivity)
      weight := h.weight.trans (Nat.mul_le_mul_right _ (by omega))
      size := count, right := V, decode := W, right_ok := rv, decode_ok := rw, vector := work }
  exact ⟨L,hx,cleanV,cleanW,fun i _ j _ o _ =>
    (L.expanded i j o).trans (a.powered h t i j o)⟩


open IntegralPlain SmoothOrders
def sourceCode (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) :
    Emitted (limits n q (I^t) (x^t) (y^t) (overhead C))
      (I^t) (x^t) (y^t) (k^t) m q := by
  let bit (b : ℕ) (z : E m) := Height (orders m) z (2^b)
  obtain ⟨L,edge,vr,vd,ok⟩ := a.prepareCode h hn hc p s (bit (bitCap n C)) (bit (bitCap n C)) h.X h.Y h.Z
  obtain ⟨hl,hv,hp,he⟩ := bit_cost hn p L.depth
  have more {i j : ℕ} {z : E m} (le : i ≤ j) (w : bit i z) : bit j z :=
    w.weaken (Nat.pow_le_pow_right (by decide) le)
  have bits : ∀ j, bit ⌊factor (overhead C) q⌋₊ (L.table.scalar L.fs.length j) := by
    rw [← L.table_cast]
    intro j
    exact more hp (scalar_bits h.hm size L.layout L.fs (L.bands.map RationalStop.real)
      L.ports n (Stage.rate n d) edge j)
  have cost := L.compile hn hc p (bit (bitCap n C)) (bit ⌊factor (overhead C) q⌋₊) edge
    (fun c i e => more hv (vr c i e)) (fun c i e => more hv (vd c i e)) bits
  have up (l : ℕ) : factor (allowance (3*C+2)) l ≤ factor (overhead C) l :=
    raise_cost (by unfold overhead; linarith) _
  have ar := area_pos (I:=I^t) (x:=x^t) (y:=y^t)
  let networks : ∀ u v : ℕ, q ≤ u*v → {N : Batch L.formula u v //
      CoordinateBatchHeight.Heights (tower m).D N (limits n q (I^t) (x^t) (y^t) (overhead C)).leftBits (limits n q (I^t) (x^t) (y^t) (overhead C)).rightBits (limits n q (I^t) (x^t) (y^t) (overhead C)).outputBits ∧
      N.first.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).first u v ∧ N.right.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).right ∧ N.decode.cost ≤ (limits n q (I^t) (x^t) (y^t) (overhead C)).decode} := by
    intro u v room
    obtain ⟨N,l,r,o,bill,vec⟩ := cost.networks u v room
    have upper := vec.trans (mul_le_mul_of_nonneg_left (up _) ar)
    refine ⟨N,⟨fun c i e => more hl (l c i e),r,o⟩,?_,?_,?_⟩
    · exact Nat.le_floor (bill.trans (mul_le_mul_of_nonneg_left (up _)
        (mul_nonneg (by positivity) ar)))
    · exact Nat.le_floor ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans upper)
    · exact Nat.le_floor ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans upper)

  refine ⟨⟨_,_,(a.exponent)*t,?_,?_,(Nat.mul_le_mul_right t h.scale).trans he,
    L.formula,ok,fun u v room => ⟨(networks u v room).1,(networks u v room).2⟩⟩,networks⟩
  · exact Nat.le_floor (cost.terms.trans (mul_le_mul_of_nonneg_left (up q) ar))
  · exact Nat.le_floor (cost.extra.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (up _) ar) saving_pos))

end Flat.Data
end ThinMatmul.BudgetTransfer
