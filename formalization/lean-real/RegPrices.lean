import RegTrace
import RegStage

/-! Uniform estimate on rendering register operands of each selected
batch, including all primary inputs and free output reads. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace ThinMatmul.BudgetTransfer
open WireNames Transpose GroupedRect.Combine GroupedCopies IntegralList
open Cascade.Compile (Poly)

variable {K : Type} [Lean.Grind.CommRing K] {I x y k r e u v z t : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))
variable {F : ListForm K (Target I x y k) r e} {B : Batch F u v}

def NamedRaw.cost (g : NamedRaw z t B) :=
  charge B.first g.left + charge B.right g.right + charge B.decode g.out

def costLimit (z : ℕ) :=
  (2*z + z*z*(z*(z*z)+z)+z+z*(z*z))*((2*(z+10)+1)*(z+1))

theorem costLimit_poly {f : ℕ → ℕ} (p : Poly f) : Poly (fun m => costLimit (f m)) := by
  have r := p.mul (p.mul p)
  have h := Poly.constant 2
  have e := Poly.constant 1
  exact (((((h.mul p).add ((p.mul p).mul (r.add p))).add p).add r).mul
    (((h.mul (p.add (Poly.constant 10))).add e).mul (p.add e)))

omit [Lean.Grind.CommRing K] in
private theorem reads {X Y : Type} [Fintype Y] (P : Network K X Y) :
    P.outputs.size ≤ Fintype.card Y := by
  classical
  unfold Schedule.size
  rw [← List.toFinset_card_of_nodup P.outDistinct]
  exact Finset.card_le_univ _

theorem NamedRaw.cost_le (g : NamedRaw z t B)
    (hi : I ≤ z) (hx : x ≤ z) (hy : y ≤ z) (hk : k ≤ z)
    (hu : u ≤ z) (hv : v ≤ z) (hr : r ≤ z) (he : e ≤ z)
    (ht : 2304*t ≤ z) (raw : streamSize B ≤ z) :
    g.cost ≤ costLimit z := by
  have i := reads B.first
  have j := reads B.right
  have l := reads B.decode
  simp only [GroupedRect.Combine.Keys,GroupedRect.Combine.Block,FiniteFormula.Grid,
    Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at i j l
  have ii : B.first.outputs.size ≤ z*z*(z*(z*z)+z) := i.trans (by gcongr)
  have ll : B.decode.outputs.size ≤ z*(z*z) := l.trans (by gcongr)
  have jj := j.trans hr
  unfold streamSize at raw
  let m := (2*(z+10)+1)*(z+1)
  have bound {X Y : Type} (P : Network K X Y) {d : ℕ} (a : Labels z d P.Reg) (le : d ≤ z+10) :
      charge P a ≤ (P.inputs.size+2*P.gates.length+P.outputs.size)*m :=
    (charge_le P a).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (Nat.mul_le_mul_left _ le))))
  have f := bound _ g.left (by omega)
  have g₁ := bound _ g.right (by omega)
  have g₂ := bound _ g.out (by omega)
  refine (Nat.add_le_add (Nat.add_le_add f g₁) g₂).trans ?_
  rw [← add_mul,← add_mul]
  apply Nat.mul_le_mul_right
  omega

open ShortListScale IntegralPlain
namespace Flat.Data
variable {m n C d q D N : ℕ} (a : Data I x y k m)

theorem raw_guard (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^SmoothOrders.commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    let T := a.sourceCode hn hc p s size h
    T.1.extra ≤ regBound C D N ∧ BudgetTransfer.emittedSize T room ≤ regBound C D N := by
  let G := limits n q (I^t) (x^t) (y^t) (overhead C)
  have small := (guarded_power p fit).1
  have b : 6*N^(sourceDegree D C) ≤ regBound C D N := Nat.le_add_left _ _
  have sv : savingFactor n q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity))
  have ha : 0 ≤ overhead C := by unfold overhead; linarith [(allow (3*C+2)).1, Nat.cast_nonneg (α:=ℝ) (3*C+2)]
  have ex : G.extra ≤ G.right := by
    apply Nat.floor_mono
    exact (mul_le_of_le_one_right (mul_nonneg area_pos nonneg) sv).trans
      (mul_le_mul_of_nonneg_left (grow ha p.many) area_pos)
  refine ⟨(a.sourceCode hn hc p s size h).1.rows.trans (ex.trans ?_),
    (a.emittedSize hn hc p s size h room small hu hv sizes).trans b⟩
  have lim : 2*G.first u v + 2*G.right + 2*G.decode ≤ regBound C D N :=
    (source_bound _ _ _ _ p small hu hv sizes).trans b
  omega

end Flat.Data
end ThinMatmul.BudgetTransfer
