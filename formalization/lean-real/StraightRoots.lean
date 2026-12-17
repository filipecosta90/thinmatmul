import BodyColumns
import ChainRows

/-! A product of transforms with independently chosen forward and inverse
coordinates. Each layer clears one denominator, including the forward layers. -/
namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra SmoothOrders PackedFourier ChainRows
open IntegralAlgebra.RootSteps (Slot load bound view select_load port wire wire_port slots slots_size)
open IntegralAlgebra.BodyColumns.Action (Entry)
open IntegralLayers (Factor Coeff raw cleared)
open MultiState (Config Shape Leg)
open Interpolate (prod)
open Panel (total total_congr)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s n H p : ℕ} {hm : 0 < m} {T : Type} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m w)

abbrev capacity (n : ℕ) := reservation n (2^(n+1))

def root : Transform (K R.1) (capacity n) := by
  have spec := cap_order R (t:=2^(n+1)) (.inl (by simp [needed]))
  have hw := lt_of_lt_of_le (Nat.two_pow_pos _) spec.1
  exact ⟨_,spec.2.1,_,_,principal_product R.1 hw spec.2.2,
    Fourier.unit_divisor spec.2.2 _ (unit R.1)⟩

theorem root_le : 2^(n+1) ≤ (root R).n :=
  (cap_order R (t:=2^(n+1)) (.inl (by simp [needed]))).1

def parts : List (Part m) :=
  let h := cap_order R (t:=2^(n+1)) (.inl (by simp [needed]))
  shortParts R.1 (lt_of_lt_of_le (Nat.two_pow_pos _) h.1) h.2.2

abbrev RootCells (hm : 0 < m) (s C : ℕ) := Fin s → Fin C → Fin C → Entry hm 1

def step (hm : 0 < m) (T : Type) (A : RootCells hm s C) (i : Fin s) :
    Factor (extension hm).h (m : E m) (Slot T s C) C where
  exponent := 1
  rows x := {
    main := (x,Coeff.integral _ _ _ 0)
    extra := (List.finRange C).map fun k =>
      ((x.1,Function.update x.2 i k),A i (x.2 i) k)
    fit := by simp }

def program (hm : 0 < m) (T : Type) (A : RootCells hm s C) (l : List (Fin s)) :=
  l.reverse.map (step hm T A)

theorem root_depth (hm : 0 < m) (T : Type) (A : RootCells hm s C) :
    (program hm T A (List.finRange s)).length = s := by simp [program]

theorem integral (hm : 0 < m) (T : Type) (A : RootCells hm s C) (l : List (Fin s)) :
    IntegralLayers.exponent (program hm T A l) = l.length := by
  simp [IntegralLayers.exponent,program,Function.comp_def,step]

theorem edges {B : ℕ} (hm : 0 < m) (T : Type) (A : RootCells hm s C) (l : List (Fin s))
    (h : ∀ i a b, Height (orders m) (A i a b).cleared (2^B)) :
    ∀ f ∈ cleared (program hm T A l), EdgeBits m B f := by
  intro f hf x e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  rcases List.mem_cons.mp he with rfl | he
  · simp only [Factor.cleared,step,Coeff.integral,IntegralLayers.coeffs,Lean.Grind.Semiring.mul_zero]
    exact Height.zero _ _
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
    exact h _ _ _

theorem apply_step (hm : 0 < m) (A : RootCells hm s C) (i : Fin s)
    (v : Slot T s C → K hm) (u : Slot T s C) :
    Layer.applyStep (step hm T A i).raw v u =
      total (List.finRange C) fun k =>
        (A i (u.2 i) k).raw * v (u.1,Function.update u.2 i k) := by
  simp only [Layer.applyStep,Layer.Row.eval,Layer.Row.read,Factor.raw,IntegralLayers.coeffs,step,
    Coeff.integral,(extension hm).h.zero,Lean.Grind.Semiring.zero_mul,
    GradedExpansion.Plan.sumOn,total,List.map_map]
  rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
  rfl

private theorem focus {R : Type} [Lean.Grind.CommRing R] (f : Fin s → R) (i : Fin s) :
    prod f = f i * prod (fun k => if k = i then 1 else f k) := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prod,List.ofFn_succ,Lean.Grind.Semiring.one_mul]
    · have eq := ih (fun k => f k.succ) j
      simp only [prod,List.ofFn_succ,List.prod_cons,Ne.symm (Fin.succ_ne_zero j),
        Fin.succ_inj,ite_false] at *
      rw [eq,← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (f 0),
        Lean.Grind.Semiring.mul_assoc]

def kernel (hm : 0 < m) (A : RootCells hm s C) (l : List (Fin s))
    (a x : Fin s → Fin C) : K hm :=
  prod fun i => if i ∈ l then (A i (x i) (a i)).raw else
    if a i = x i then 1 else 0

private theorem kernel_step (hm : 0 < m) (A : RootCells hm s C) (i : Fin s)
    (l : List (Fin s)) (hi : i ∉ l) (a x : Fin s → Fin C) (k : Fin C) :
    (A i (x i) k).raw * kernel hm A l a (Function.update x i k) =
      if a i = k then kernel hm A (i::l) a x else 0 := by
  unfold kernel
  rw [focus _ i,focus (fun j => if j ∈ i::l then _ else _) i]
  simp only [List.mem_cons_self,ite_true,hi,ite_false,Function.update_self]
  by_cases h : a i = k
  · simp only [h,ite_true,Lean.Grind.Semiring.one_mul]
    apply congrArg (_ * ·)
    apply congrArg prod
    funext j
    by_cases e : j = i
    · simp [e]
    · simp [e,Function.update_of_ne]
  · simp [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]

theorem apply_program {U : Type} (hm : 0 < m) (A : RootCells hm s C) (a : U → Fin s → Fin C)
    (v : T → U → K hm) (xs : List U) (l : List (Fin s)) (nd : l.Nodup) (u : Slot T s C) :
    Layer.run (raw (program hm T A l))
      (fun z => total xs fun x => v z.1 x * (if a x = z.2 then 1 else 0)) u =
      total xs fun x => v u.1 x * kernel hm A l (a x) u.2 := by
  induction l generalizing u with
  | nil =>
    have kernel_nil (x : U) : kernel hm A [] (a x) u.2 = if a x = u.2 then 1 else 0 := by
      simp only [kernel,List.not_mem_nil,ite_false]
      exact Interpolate.prod_delta _ _
    simp only [kernel_nil]
    rfl
  | cons i l ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    have steps : raw (program hm T A (i::l)) =
        raw (program hm T A l) ++ [(step hm T A i).raw] := by
      simp [raw,program]
    rw [steps,Layer.run_append]
    change Layer.applyStep (step hm T A i).raw _ u = _
    rw [apply_step]
    simp only [ih nd,← BatchRestriction.pull]
    rw [Panel.exchange]
    apply total_congr
    intro x _
    refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange C) (a x i)
      (List.mem_finRange _) (fun _ => v u.1 x * kernel hm A (i::l) (a x) u.2))
    apply total_congr
    intro k _
    rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm _ (v u.1 x),
      Lean.Grind.Semiring.mul_assoc,kernel_step _ _ _ _ hi]
    split <;> simp [Lean.Grind.Semiring.mul_zero]

theorem apply_transform {U : Type} [DecidableEq U] (hm : 0 < m) (A : RootCells hm s C)
    (xs : List U) (nd : xs.Nodup)
    (pick : T → (Fin s → ℕ) → U) (hit : T → U → Prop) [∀ t u, Decidable (hit t u)]
    (coord : U → Fin s → ℕ) (pos : 0 < C)
    (match_coord : ∀ t x y, pick t y = x ↔ hit t x ∧ coord x = y)
    (fit : ∀ x ∈ xs, ∀ i, coord x i < C) (v : U → K hm) (u : Slot T s C) :
    Layer.run (raw (program hm T A (List.finRange s))) (load xs pick v) u =
      total xs (fun x => v x * if hit u.1 x then
        prod (fun i => (A i (u.2 i) (bound pos (coord x) i)).raw) else 0) := by
  rw [funext (select_load xs nd pick hit coord pos match_coord fit v)]
  rw [apply_program hm A (fun x => bound pos (coord x))
    (fun a x => if hit a x then v x else 0) xs _ (List.nodup_finRange _)]
  apply total_congr
  intro x _
  simp only [kernel,List.mem_finRange,ite_true]
  split <;> simp [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]

end
end ThinMatmul.Aspect.Scale
