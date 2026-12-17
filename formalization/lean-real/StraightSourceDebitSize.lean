import StraightSourceDebitActual

/-! Bound the total number of preprojection instructions, including
every scattering input, for a compiled row and a supplied array shape. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 220000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralPlain ShortListScale SmoothOrders SourceDebit
open GroupedCopies GroupedRect.Combine Transpose
variable {n q t d C I x y k m u v N D : ℕ}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def streamSize {e r : ℕ} {K : Type} [Lean.Grind.CommRing K]
    {F : IntegralList.ListForm K (Target I x y k) r e} (T : Batch F u v) :=
  T.first.inputs.size + T.first.gates.length + (T.right.inputs.size + T.right.gates.length) +
    (T.decode.inputs.size + T.decode.gates.length)

def emittedSize {B : Budget} (a : Emitted B I x y k m q) (room : q ≤ u*v) : ℕ :=
  streamSize (a.2 u v room).1

theorem emittedSize_le {B : Budget} (a : Emitted B I x y k m q) (room : q ≤ u*v)
    (h : compactSource a room) :
    emittedSize a room ≤ 2 * B.first u v + 2*B.right + 2*B.decode := by
  obtain ⟨_,sx,sy,sz⟩ := (a.2 u v room).2
  exact Nat.add_le_add (Nat.add_le_add (h.1.bound.trans (Nat.mul_le_mul_left _ sx))
    (h.2.1.bound.trans (Nat.mul_le_mul_left _ sy))) (h.2.2.bound.trans (Nat.mul_le_mul_left _ sz))

namespace Flat
def sourceDegree (D C : ℕ) :=
  let c := 3*C+2
  D+(D+D)+(6*c+32+c+PathCount.factor c c+2+5000)+2

theorem sourceDegree_eq (D C : ℕ) :
    sourceDegree D C = D+(D+D)+⌈overhead C⌉₊+2 := by
  let c := 3*C+2
  have e : overhead C = ((6*c+32+c+PathCount.factor c c+2+5000:ℕ):ℝ) := by
    unfold overhead allowance c
    push_cast
    rfl
  rw [e,Nat.ceil_natCast]
  rfl

theorem source_factor_bound (C : ℕ) (room : 2^q ≤ N) :
    factor (overhead C) q ≤ (N:ℝ)^⌈overhead C⌉₊ := by
  refine (raise_cost (Nat.le_ceil (overhead C)) q).trans ?_
  rw [factor,mul_comm,← Nat.cast_mul,Real.rpow_natCast,pow_mul]
  exact_mod_cast Nat.pow_le_pow_left room ⌈overhead C⌉₊

private theorem bound_floor {a : ℝ} {r : ℕ} (h : a ≤ (N:ℝ)^r) : ⌊a⌋₊ ≤ N^r := by
  have h' : a ≤ ((N^r:ℕ):ℝ) := by simpa using h
  exact (Nat.floor_mono h').trans_eq (Nat.floor_natCast _)

theorem source_bound (I x y C : ℕ) (p : WideList.Parameters n (Φ n) q t d)
    (fit : 2^q ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    let B := limits n q (I^t) (x^t) (y^t) (overhead C)
    2*B.first u v + 2*B.right + 2*B.decode ≤ 6*N^(sourceDegree D C) := by
  intro B
  have ax : area (I^t) (x^t) (y^t) ≤ (N:ℝ)^(D+(D+D)) := by
    rw [area,pow_add,pow_add]
    exact_mod_cast Nat.mul_le_mul sizes.1 (Nat.mul_le_mul sizes.2.1 sizes.2.2)
  have nv : 0 < N := (Nat.two_pow_pos _).trans_le fit
  have uu : (u:ℝ)*v ≤ (N:ℝ)^2 := by rw [sq]; exact_mod_cast Nat.mul_le_mul hu hv
  have vy : B.right ≤ N^(sourceDegree D C) := by
    rw [sourceDegree_eq]
    refine le_trans (bound_floor (mul_le_mul ax (source_factor_bound C fit) nonneg (by positivity)
      |>.trans_eq (pow_add _ _ _).symm)) ?_
    exact Nat.pow_le_pow_right nv (Nat.le_add_right _ _)
  have vx : B.first u v ≤ N^(sourceDegree D C) := by
    apply bound_floor
    have ff := source_factor_bound C ((Nat.pow_le_pow_right (by decide : 0 < 2) p.many).trans fit)
    refine (mul_le_mul (mul_le_mul uu ax area_pos (by positivity)) ff nonneg (by positivity)).trans_eq ?_
    rw [sourceDegree_eq,pow_add _ (D+(D+D)+⌈overhead C⌉₊) 2,pow_add _ (D+(D+D))]
    ring
  exact (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 vx) (Nat.mul_le_mul_left 2 vy))
    (Nat.mul_le_mul_left 2 vy)).trans_eq (by ring)

theorem Data.emittedSize (a : Data I x y k m) (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (room : q ≤ u*v)
    (fit : 2^q ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D) :
    BudgetTransfer.emittedSize (a.sourceCode hn hc p s size h) room ≤
      6*N^(sourceDegree D C) :=
  (emittedSize_le _ room (a.raw hn hc p s size h room)).trans (source_bound _ _ _ _ p fit hu hv sizes)

end Flat
end ThinMatmul.BudgetTransfer
