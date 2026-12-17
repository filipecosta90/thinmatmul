import TiltFactoryCalendar

/-! Uniform payment at the scale of the admitted power. This includes
the new denominator, both signed scores, the intermediate products,
and the generation and traversal of every scheduled key. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4400
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open IntegerChoice
open ThinMatmul.Dyadic (Pair band visits stride schedule level)
open Sweep.Trial (unitCost product product_size)
open Cascade.Compile (Poly sum_bounded)
open ShortListScale
open ActualGains (pairs)
variable {n N j q : ℕ}

structure Admitted (n j q N : ℕ) : Prop where
  large : 513 ≤ n
  aspect : j ≤ n
  depth : Φ n ≤ q
  guard : 2^(n*q) ≤ N

namespace Admitted
variable (a : Admitted n j q N)
include a

theorem length : 2^n ≤ N := by
  have qn := (parameters a.large a.depth).large.trans a.depth
  have e := a.large
  exact (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega : 0<q))).trans a.guard

theorem small : n ≤ N := Nat.lt_two_pow_self.le.trans a.length

theorem lv : 2^(level n) ≤ N :=
  (Nat.pow_le_pow_right (by decide) (level_le ((show 2 ≤ 513 by decide).trans a.large))).trans a.length

theorem many : (pairs n).length ≤ N*N :=
  (Dyadic.steps (level n) n).trans (Nat.mul_le_mul a.small a.lv)

theorem low : 2^(3*q) ≤ N :=
  (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ ((by decide : 3 ≤ 513).trans a.large))).trans a.guard

theorem state_size (l ps : List Pair) (e : l++ps = pairs n) :
    let c := build n j ps
    c.den ≤ N ∧ c.left.natAbs ≤ 2*N*N ∧ c.right.natAbs ≤ 2*N*N := by
  have hn := a.large
  have law := IntegerChoice.ratio (show 0 < n by omega) a.aspect
  have dep : n*Population.r n*Population.ell n ≤ q := by rw [Nat.mul_assoc];exact a.depth
  have h := stage law false (by omega) dep e
  rw [← build_eq] at h
  have d := h.1.trans a.low
  have lim := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a.small) d
  exact ⟨d,(h.2 false).trans lim,(h.2 true).trans lim⟩

theorem operands (l ps : List Pair) (x : Pair) (e : l++x::ps = pairs n) (i : Bool) :
    let s := build n j ps
    let b := first false s.project.num [false,true]
    ((width x:ℤ)*s.project.num i).natAbs ≤ 2*N*N ∧
    (2*(s.den:ℤ)*((if b=i then (n:ℤ) else 0)-weights j n i)).natAbs ≤ 2*N*N := by
  have hn := a.large
  have law := IntegerChoice.ratio (show 0 < n by omega) a.aspect
  have dep : n*Population.r n*Population.ell n ≤ q := by rw [Nat.mul_assoc];exact a.depth
  have h := products law false (by omega) dep e i
  rw [← build_eq] at h
  have lim := Nat.mul_le_mul (Nat.mul_le_mul_left 2 a.small) a.low
  exact ⟨h.1.trans lim,h.2.trans lim⟩

def span (N : ℕ) := 2*N+N+2*N+N+2*N+2*N*N+2*N*N+8

theorem volume_bound (l : List Pair) (x : Pair) (ps : List Pair) (e : l++x::ps = pairs n) :
    volume n j x (build n j ps) ≤ span N := by
  obtain ⟨d,left,right⟩ := a.state_size (l++[x]) ps (by simpa)
  have mem : x ∈ pairs n := by rw [←e];simp
  obtain ⟨u,h⟩ := pair_size x mem
  have un := u.trans a.length
  have hn := h.trans a.length
  have nn := a.small
  have jn := a.aspect.trans nn
  unfold volume span
  gcongr

theorem build_bound (l ps : List Pair) (e : l++ps = pairs n) :
    (build n j ps).cost ≤ 16+ps.length*(64*unitCost (span N)) := by
  induction ps generalizing l with
  | nil => simp [build]
  | cons x ps ih =>
    simp only [build,Cache.advance,List.length_cons]
    rw [Nat.succ_mul ps.length,← Nat.add_assoc 16]
    exact Nat.add_le_add (ih (l++[x]) (by simpa))
      (Nat.mul_le_mul_left _ (unit_mono (a.volume_bound l x ps e)))

theorem paid : (cache n j).cost ≤ 16+(N*N)*(64*unitCost (span N)) :=
  (a.build_bound [] (pairs n) rfl).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ a.many) _)

end Admitted

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
