import VectorBranchFork

/-!
# Residues of the direct binary split

Ordinary columns touch only their own residue modulo the shift.
The exchange column uses the reflected monomial index. For a fixed
parent slot, each of the p+3 column classes therefore has at most
p+1 possible predecessors, regardless of monomial length.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open PolynomialSplit BinarySplit
open BatchRestriction (impulse Cell)
open Interpolate (unitPoly)
open Fork (Digit label address)
noncomputable section
variable {m p a b c n r u v t : ℕ} {hm : 0 < m}

namespace Residue

def Has (r t : ℕ) (x : Poly (K hm)) := ∀ i, i%r ≠ t → x i = 0

theorem has_zero : Has r t (0 : Poly (K hm)) := fun _ _ => rfl

theorem Has.add {x y : Poly (K hm)} (hx : Has r t x) (hy : Has r t y) : Has r t (x+y) := by
  intro i h
  rw [add_at,hx i h,hy i h,Lean.Grind.Semiring.add_zero]

theorem Has.neg {x : Poly (K hm)} (hx : Has r t x) : Has r t (-x) := by
  intro i h
  change -(x i) = 0
  rw [hx i h,Lean.Grind.AddCommGroup.neg_zero]

theorem Has.shifted {x : Poly (K hm)} (hx : Has r t x) : Has r t (shift r x) := by
  intro i h
  unfold shift
  split
  · rename_i le
    apply hx
    have e : (i-r)%r = i%r := by
      rw [← Nat.add_mod_left r (i-r),Nat.add_sub_of_le le]
    exact e ▸ h
  · rfl

theorem Has.dropped {x : Poly (K hm)} (hx : Has r t x) (k : ℕ) : Has r t (drop (k*r) x) := by
  intro i h
  exact hx _ (by simpa [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_left,
    Nat.add_mul_mod_self_right] using h)

theorem Has.merged {x : Poly (K hm)} (hx : Has r t x) (n : ℕ) (j : Fin (n+1)) :
    Has r t (merge r n x 0 j) := by
  induction n generalizing x with
  | zero =>
    have e : j = 0 := by omega
    rw [e]; exact hx
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      intro i h
      simp only [merge,cons_zero,zero_at,shift_zero]
      change low r x i - 0 = 0
      rw [Lean.Grind.Ring.sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,
          Lean.Grind.Semiring.add_zero]
      unfold low
      split
      · exact hx i h
      · rfl
    | succ j =>
      rw [merge,cons_succ,add_at]
      refine Has.add ?_ (ih (x:=drop r x) (by simpa using hx.dropped 1) j)
      cases j using Fin.cases <;> exact has_zero

theorem combined {g : Rows (K hm) (n+1)} (h : ∀ j, Has r t (g j)) :
    Has r t (combine r n g) := by
  induction n with
  | zero => exact h _
  | succ n ih => exact (h _).add (ih (g:=tail g) (fun j => h j.succ)).shifted

theorem back {g : Rows (K hm) n} {z : Poly (K hm)}
    (h : ∀ j, Has r t (g j)) (q : Has r t z) (j : Fin (n+1)) :
    Has r t (backwards r n g z j) := by
  induction n with
  | zero =>
    rw [show j = 0 from by omega]; exact q
  | succ n ih =>
    have child := ih (g:=tail g) (fun j => h j.succ)
    cases j using Fin.cases with
    | zero => exact (h _).add (child 0).shifted
    | succ j => exact child j

def position : Digit p u v → ℕ
  | .inl y => y.2
  | .inr y => u+v-1-y.val

theorem input (y : Digit p b (c+a)) (x : Cell p (b+r))
    (live : inputMap (K:=K hm) a b c r (label y) (address y) x ≠ 0) :
    position y % r = x.2.val % r := by
  by_contra bad
  apply live
  cases y with
  | inl y =>
    have atom (j : Fin (p+2)) : Has r (position (Sum.inl (β:=Fin (c+a)) y) % r)
        (single (K:=K hm) (y.1,y.2.val) j) := by
      intro i h
      have ne : i ≠ y.2.val := fun e => h (congrArg (· % r) e)
      unfold single
      split <;> simp [ne,unitPoly]
    change single (K:=K hm) (y.1,y.2.val) x.1.castSucc x.2.val -
      shift r (single (y.1,y.2.val) x.1.succ) x.2.val = 0
    rw [atom _ _ (Ne.symm bad),(atom _).shifted _ (Ne.symm bad)]
    grind
  | inr y =>
    have pq : Has r ((b+(c+a)-1-y.val)%r)
        (pack (K:=K hm) b (c+a) 0 0 (unitPoly y.val)) := by
      intro i h
      unfold pack
      split
      · rfl
      split
      · rename_i lt
        have ne : b+(c+a)-1-i ≠ y.val := by
          intro e
          apply h
          exact congrArg (· % r) (by omega)
        simp [unitPoly,ne]
      · rfl
    exact pq.merged p x.1 x.2.val (Ne.symm bad)

theorem output (y : Digit p (b+a) c) (x : Cell p (b+r+a))
    (live : outputMap (K:=K hm) a b c r (label y) (address y) x ≠ 0) :
    position y % r = x.2.val % r := by
  have atom (j) : Has r (x.2.val%r) (impulse (K:=K hm) x j) := by
    intro i h
    have ne : x.2.val ≠ i := fun e => h (congrArg (· % r) e.symm)
    simp [impulse,ne]
  by_contra bad
  apply live
  cases y with
  | inl y => exact back atom ((combined atom).dropped (p+1)).neg y.1 y.2.val bad
  | inr y =>
    change middle (b+a) c (combine r p (impulse (K:=K hm) x)) y.val = 0
    rw [middle,ite_eq_left y.isLt]
    exact combined atom _ bad

def channel : Digit p u v → Fin (p+3)
  | .inl y => Fin.castSucc y.1
  | .inr _ => Fin.last (p+2)

theorem determine {x y : Digit p u v}
    (h : channel x = channel y) (e : position x = position y) : x = y := by
  cases x <;> cases y <;> simp [channel,position,Fin.ext_iff] at * <;> grind

theorem count [DecidableEq (K hm)] (size : (p+1)*r = u+v)
    (F : Digit p u v → K hm) (off : ∀ y, F y ≠ 0 → position y % r = t) :
    (Finset.univ.filter (fun y => F y ≠ 0)).card ≤ (p+3)*(p+1) := by
  let live := Finset.univ.filter (fun y => F y ≠ 0)
  have pos (y : Digit p u v) : position y < (p+1)*r := by
    rw [size]
    cases y <;> simp only [position] <;> omega
  have fits (y : Digit p u v) : position y / r < p+1 := by
    have hr : 0 < r := Nat.pos_of_ne_zero (fun e => by have := pos y; simp [e] at this)
    exact (Nat.div_lt_iff_lt_mul hr).mpr (pos y)
  let j := fun y : live => (channel y.val,(⟨position y.val/r,fits y.val⟩ : Fin (p+1)))
  have inj : Function.Injective j := by
    intro x y e
    have side : channel x.val = channel y.val := congrArg Prod.fst e
    have div : position x.val/r = position y.val/r := congrArg (fun z => z.2.val) e
    have eq (z : live) : position z.val % r = t := off _ (Finset.mem_filter.mp z.property).2
    apply Subtype.ext
    apply determine side
    have a := Nat.mod_add_div (position x.val) r
    have b := Nat.mod_add_div (position y.val) r
    rw [eq x,div] at a
    rw [eq y] at b
    exact a.symm.trans b
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end Residue
end
end ThinMatmul.IntegralAlgebra.VectorBranch
