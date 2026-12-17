import MeshScales

/-! The allocation used to account for one simultaneous engine also
bounds the number of prime choices, bit widths, moduli, array sizes
and table extents. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh
open Scale IntegralAlgebra IntegralPlain SmoothOrders ShortListScale
open SourceDebit (compact)
open Population (ell)
open Cascade.Compile (Poly)
variable {A n d C N : ℕ} {z : Size}

structure Room (C n d N : ℕ) : Prop where
  big : 513 ≤ n
  many : Φ n ≤ d
  n_le : n ≤ N
  d_le : d ≤ N
  exp_le : expense d ≤ N
  dim_le : dim n ≤ N
  bits_le : commonBits n ≤ N
  q_le : n^29 ≤ N
  count : (choices n).card ≤ N
  size : resources C n d ≤ N
  v_le : resources C n d * expense d^5 ≤ N
  compute : fuel C n d ≤ N

theorem room (u : Itinerary z C A n d) (hn : 513 ≤ n) (hd : Φ n ≤ d) :
    Room C n d (fuel C n d) := by
  have p : 0 < resources C n d :=
    lt_of_lt_of_le (Nat.mul_pos u.num_pos (Nat.mul_pos (u.width_pos .y) (u.width_pos .z)))
      (Engine.sizes u hn hd).1
  obtain ⟨big,cnt,di,hq,_,cb⟩ := room_cost hn hd
  have pos : 0 < expense d := Nat.two_pow_pos _
  have ex : expense d ≤ fuel C n d :=
    (Nat.le_self_pow (by decide : 20 ≠ 0) (expense d)).trans
      (Nat.le_mul_of_pos_left _ p)
  have small : d ≤ expense d := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  exact ⟨hn,hd,((Nat.le_self_pow (by decide : 29 ≠ 0) _).trans hq).trans ex,
    small.trans ex,ex,di.trans ex,cb.trans ex,hq.trans ex,cnt.trans ex,
    Nat.le_mul_of_pos_right _ (by positivity : 0 < expense d^20),
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (by decide : 5 ≤ 20)),le_rfl⟩

namespace Room
variable (u : Itinerary z C A n d) (p : Room C n d N)
include p

theorem lengths :
    (SmoothOrders.needed n (Loan.trace u.ts)).card ≤ 52*n*ell n :=
  distinct_lengths p.big (SingleRun.convolution n) fun _ h => (cap_call p.big u.brief h).2

theorem sizeCap :
    SmoothOrders.bound (needed n (Loan.trace u.ts)) n (2^maxBits n) ≤ N :=
  (common_bound (lengths u p)).trans p.dim_le

theorem selected (j : choices n) :
    0 < Engine.moduli n (Loan.trace u.ts) j ∧ Engine.moduli n (Loan.trace u.ts) j ≤ N :=
  ⟨((Engine.orders p.big u.brief).1 j).1,
    ((Engine.orders p.big u.brief).2.1 j).trans p.dim_le⟩

theorem padding (j : choices n) (i : needed n (Loan.trace u.ts)) :
    lengthAt n (Loan.trace u.ts) i ≤ Engine.padding n (Loan.trace u.ts) j i ∧
    Engine.padding n (Loan.trace u.ts) j i ≤ N := by
  have b := ((Engine.orders p.big u.brief).1 j).2.2.2.1 i
  have t := selected u p j
  exact ⟨b.1,(Nat.le_of_dvd t.1 b.2.2).trans t.2⟩

end Room
end ThinMatmul.Aspect.Mesh
