import RawLaunch
import VectorSchedules

/-! The exact input and output order of a first-leg program. The
ordinary and extra rows are concatenated in schedule order, even
when there are no extra rows. -/
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.RawPort
open Transpose GroupedRect.Combine FiniteFormula
open RawPort.Vector (Written)
universe w
variable {K : Type w} {u v d x y e r M : ℕ} {I : Type}

def Vector.Written.extras {l : Schedule I} (a : Written l r) (e : ℕ) :
    Written (l.either (Schedule.fin e)) (r+32) where
  out := a.out.map Sum.inl ++ (List.finRange e).map Sum.inr
  cost := a.cost + (a.out.length+e+1)*32
  ok := by rw [a.ok];rfl
  paid := by
    rw [Schedule.size_either,Schedule.size_fin,a.ok,Nat.mul_add]
    exact Nat.add_le_add (a.paid.trans (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (Nat.le_add_right ..)))) le_rfl
  pos := by rw [Schedule.size_either]; exact Nat.add_pos_left a.pos _

def FirstRun.lists {G : Network K (Inputs u v d x y) (Rows u v d x y e)}
    (b : FirstRun G M) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) :
    Lists G 200 :=
  let s := (Written.ord u hu).product (Written.ord v hv)
  let l := Written.three d x y hd hx hy
  { inputs := b.inputs.symm ▸ (s.product l).generate.widen (by decide)
    outputs := b.outputs.symm ▸ (s.product (l.extras e)).generate }

end ThinMatmul.RawPort
