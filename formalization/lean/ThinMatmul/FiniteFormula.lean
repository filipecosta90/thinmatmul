import ThinMatmul.AllSizes
import ThinMatmul.DenseNetwork

/-!
Coefficient format of the earlier finite formula lemma. The finite formula is given
by its ordinary scalar coefficients only. This file appends zero terms
when necessary and compiles the first map, including all marked rows.
-/
namespace ThinMatmul.FiniteFormula
open Lean.Grind ThinMatmul.ScanCircuit ThinMatmul.PowerFormula ThinMatmul.Transpose
open ThinMatmul.FixedWidth ThinMatmul.Scaling
universe u
variable {K : Type u} [CommRing K] {b k r e B t z N m : Nat}

abbrev Grid (b k : Nat) := Fin b × Fin k
abbrev Row (b e : Nat) := Grid b b ⊕ Fin e

def grid (b k : Nat) := (Schedule.fin b).pair (Schedule.fin k)
def rows (b e : Nat) := (grid b b).either (Schedule.fin e)

@[simp] theorem grid_size : (grid b k).size = b*k := by simp [grid]
@[simp] theorem row_size : (rows b e).size = b*b+e := by simp [rows]

theorem grid_nd : (grid b k).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)
theorem rows_nd : (rows b e).entries.Nodup :=
  Dense.distinct_sum _ _ grid_nd (List.nodup_finRange _)

def marked : Row b e → Bool
  | .inl _ => false
  | .inr _ => true

theorem counts (b e : Nat) :
    (rows b e).entries.countP (fun i => !marked i) = b*b ∧
    (rows b e).entries.countP marked = e := by
  have size : (grid b b).entries.length = b*b := grid_size
  simp [rows,Schedule.either,Schedule.fin,List.countP_map,Function.comp_def,marked,size]

structure Raw (K : Type u) (b k r e : Nat) where
  extra : Fin e → Grid b b → K
  choose : Fin r → Row b e
  right : Fin r → Grid b k → K
  output : Grid b k → Fin r → K

namespace Raw
variable (F : Raw K b k r e)

def left : Row b e → Grid b b → K
  | .inl i => basis i
  | .inr i => F.extra i

def Correct :=
  ∀ (X : Grid b b → K) (Y : Grid b k → K) (o : Grid b k),
    sumOn (List.finRange r) (fun a => F.output o a *
      (ScanCircuit.dot (grid b b).entries F.left (F.choose a) X *
       ScanCircuit.dot (grid b k).entries F.right a Y)) =
    sumOn (List.finRange b) (fun j => X (o.1,j) * Y (j,o.2))

def zeroCell (side : 2 ≤ b) : Grid b b := (⟨0,by omega⟩,⟨0,by omega⟩)

def seed (side : 2 ≤ b) : Formula K b k (Row b e) (Option (Fin r)) where
  N := Dense.network (grid b b) (rows b e) grid_nd rows_nd F.left
  A := F.left
  mark := marked
  entry := Sum.elim id (fun _ => zeroCell side)
  wires := (List.finRange r).map some ++ List.replicate (b*k-r) none
  choose := fun a => a.elim (.inl (zeroCell side)) F.choose
  inputs := (grid b k).entries
  B := fun a => a.elim (fun _ => 0) F.right
  outputs := (grid b k).entries
  C := fun o a => a.elim 0 (F.output o)

theorem length (side : 2 ≤ b) : (F.seed side).wires.length = max r (b*k) := by
  simp [seed]; omega

theorem valid (side : 2 ≤ b) (h : F.Correct) :
    (F.seed side).Valid (matrixTarget b k) := by
  intro X Y o
  unfold ScanCircuit.dot
  rw [show (F.seed side).wires = (List.finRange r).map some ++ List.replicate (b*k-r) none from rfl, sum_append, sum_map]
  have empty (w : Nat) (f : Option (Fin r) → K) (hf : f none = 0) :
      sumOn (List.replicate w none) f = 0 := by
    induction w with
    | zero => rfl
    | succ w ih => rw [List.replicate_succ,sumOn_cons,hf,ih]; grind
  rw [empty _ _ (by change (0:K) * _ = 0; grind)]
  exact (AddCommMonoid.add_zero _).trans (h X Y o)

theorem tracked (side : 2 ≤ b) : (F.seed side).Tracked :=
  Dense.correct (grid b b) (rows b e) grid_nd rows_nd F.left

theorem plain (side : 2 ≤ b) : (F.seed side).Plain := by
  intro row h X
  cases row with
  | inl i => exact pairing_basis (grid b b) grid_nd i X
  | inr i => contradiction

end Raw

/-- η = 1/h. The inequalities clear denominators in the width, term
and extra-form bounds of the paper. -/
structure Good (F : Raw K b k r e) (B h : Nat) : Prop where
  side : 2 ≤ b
  cap : b ≤ B
  small : k ≤ b
  wide : b^(h-2) ≤ k^(2*h)
  terms : r^h ≤ (b*b)^h*b
  gap : 16^h * e ≤ b*b
  correct : F.Correct

def overhead (B : Nat) := 1+3*(B*B+B*B)

theorem wide (theta : 0 < t) (bound : b^(denominator t z-2) ≤ k^(2*denominator t z))
    (side : 2 ≤ b) : b^(z+1) ≤ k^(2*(z+2)) := by
  apply (Nat.pow_le_pow_iff_left (by omega : 8*t ≠ 0)).mp
  rw [← Nat.pow_mul,← Nat.pow_mul]
  have h : (z+1)*(8*t) ≤ denominator t z - 2 := by
    unfold denominator step
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add (2*t) z]
    grind
  rw [show 2*(z+2)*(8*t) = 2*denominator t z by unfold denominator step; grind]
  exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h) bound


variable (F : Raw K b k r e)

theorem compile (theta : 0 < t) (h : Good F B (denominator t z)) :
    FormulaOK (F.seed h.side) B t z (overhead B) := by
  refine ⟨?_, h.cap, wide theta h.wide h.side, (grid b k).covers,
    F.valid h.side h.correct, F.tracked h.side, F.plain h.side⟩
  have bb := Nat.mul_le_mul h.cap h.cap
  have ex : e ≤ b*b :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) h.gap
  have size : (F.seed h.side).N.inputs.size = b*b := grid_size
  have cap : b*b + e ≤ B*B + B*B := Nat.add_le_add bb (Nat.le_trans ex bb)
  have rk : (grid b k).entries.length ≤ (F.seed h.side).wires.length := by
    rw [F.length]
    exact Nat.le_trans (Nat.le_of_eq grid_size) (Nat.le_max_right _ _)
  refine ⟨h.side,theta,size,(counts b e).1.trans size.symm,?_,?_,?_,rk,rk,?_⟩
  · rw [size]
    change 16^_ * (rows b e).entries.countP marked ≤ _
    rw [(counts b e).2]; exact h.gap
  · change (Dense.network _ _ grid_nd rows_nd F.left).cost ≤ _
    rw [Dense.cost,grid_size,row_size,size]
    have := Nat.mul_le_mul_left (3*(b*b)) cap
    unfold overhead
    grind
  · unfold overhead; omega
  · rw [F.length]
    by_cases hkr : b*k ≤ r
    · rw [Nat.max_eq_left hkr]; exact h.terms
    · rw [Nat.max_eq_right (by omega)]
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left b h.small) _)
        (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) h.side))

/-- The scalar formula used by the reduction. -/
def ExistsFormula (K : Type u) [CommRing K] (B h : Nat) :=
  ∃ b k r e, ∃ F : Raw K b k r e, Good F B h

/-- Certificates contain the actual formula and the actual program.
In work mode the budget includes all panel operations. In rank mode
it excludes just the panel's internal linear work. -/
structure Certificate (mode : Mode) (K : Type u) [CommRing K] (N m t z : Nat) where
  b : Nat
  k : Nat
  r : Nat
  e : Nat
  F : Raw K b k r e
  side : 2 ≤ b
  algorithm : Implementation mode K b k (denominator t z) N m

namespace Certificate
variable {mode : Mode} (C : Certificate mode K N m t z)
def run := C.algorithm.run (C.F.seed C.side)
def products := C.algorithm.products (C.F.seed C.side)
def work := C.algorithm.work (C.F.seed C.side)
def Correct := ∀ X Y, C.run X Y = Crop.multiply X Y
end Certificate

theorem reduction {mode : Mode} {c : Nat} (theta : 0 < t)
    (finite : ExistsFormula K B (denominator t z)) (panels : Panels mode K t c)
    (pos : 0 < N) (want : m^(2*(z+2)) ≤ N^z) :
    0 < saving B t z ∧
    ∃ (C : Certificate mode K N m t z) (q : Nat),
      C.Correct ∧ 0 < q ∧ N ≤ q^saving B t z ∧
      C.products*q ≤ N*N*(q + rankCap B t z c) ∧
      C.work ≤ workCap B t z (overhead B) c * (N*N) := by
  obtain ⟨b,k,r,e,G,h⟩ := finite
  have ok := compile G theta h
  obtain ⟨A,q,hq,hs,hw,hp,hc⟩ := all_sizes _ ok panels pos want
  exact ⟨positive _ ok,⟨b,k,r,e,G,h.side,A⟩,q,hc,hq,hs,hp,hw⟩

/-- The full fixed-width product bound from the scalar statement
of the earlier finite formula lemma with η=1/(8·262144·(z+2)). -/
theorem rank (finite : ExistsFormula K B (denominator 262144 z))
    (pos : 0 < N) (want : m^(2*(z+2)) ≤ N^z) :
    0 < saving B 262144 z ∧
    ∃ (C : Certificate .rank K N m 262144 z) (q : Nat),
      C.Correct ∧ 0 < q ∧ N ≤ q^saving B 262144 z ∧
      C.products*q ≤ N*N*(q + rankCap B 262144 z 16) := by
  obtain ⟨hp,C,q,ok,hq,hs,hr,_⟩ := reduction (by decide) finite rank_panels pos want
  exact ⟨hp,C,q,ok,hq,hs,hr⟩

end ThinMatmul.FiniteFormula
