import PowerRow

/-! Bit charges for every arithmetic step of the projection along
the surviving paths, with a degree independent of the seed size. -/
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra StoppedList
open Cascade.Compile AlgebraDots
variable {n q d C t k I x y L N D m : ℕ} {ρ : ℝ}
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096

def labelCap (C D N : ℕ) :=
  let paths := N^(D+(D+D)+(3*C+2)) * N^(PathCount.factor (C+C) C)
  paths * ((N^C*N+2)*perProduct (N^3000)) * (width (N^C) (N^3000) (N^C) N)^2

theorem labelCap_poly (C D : ℕ) : Poly (labelCap C D) := by
  have h := Poly.linear
  have r := h.power 3000
  have a := h.power C
  have p := ((h.power (D+(D+D)+(3*C+2))).mul (h.power (PathCount.factor (C+C) C)))
  have f := (Poly.constant 2).mul r
  have per : Poly (fun N => perProduct (N^3000)) := r.mul ((r.mul f).add f)
  have w : Poly (fun N => width (N^C) (N^3000) (N^C) N) :=
    (((((a.mul h).add (Poly.constant 1)).mul (a.add f)).add r).add (Poly.constant 1))
  exact (p.mul (((a.mul h).add (Poly.constant 2)).mul per)).mul (w.power 2)

theorem Data.uniform_labels (a : Data I x y k m) (v : a.Valid n d C) (hn : 513 ≤ n)
    (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (room : 2^(n*q) ≤ N) (dimM : m ≤ dim n)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (fallback : Input (I^t) (x^t) (y^t)) :
    a.labelFee n C d t fallback ≤ labelCap C D N := by
  obtain ⟨sm,ht,sz⟩ := guarded_power p room
  have lim : 2^(3000*q) ≤ N^3000 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left sm _
  obtain ⟨_,_,dm,_,_,cb⟩ := Aspect.Scale.room_cost hn p.many
  have w := a.live_paths v p fallback
  have bound := arithmetic_le a.layout a.X a.bs (a.wiringCode t fallback) n (ratio n d) v.X
  have paths := w.1.trans (Nat.mul_le_mul (a.ranks v p s sm sizes)
    (show 2^(PathCount.factor (C+C) C*q) ≤ N^(PathCount.factor (C+C) C) by
      rw [mul_comm,pow_mul];exact Nat.pow_le_pow_left sm _))
  have hl := v.steps.trans (Nat.pow_le_pow_left sz C)
  have hb : bitCap n C ≤ N^C := by
    unfold bitCap
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) p.many).trans sm) _
  have hh := cb.trans lim
  have hr := (rank_bound v.hm).trans (dimM.trans (dm.trans lim))
  unfold labelFee labelCap
  refine Nat.mul_le_mul (bound.trans (Nat.mul_le_mul paths ?_)) ?_
  · unfold perProduct
    gcongr
  · unfold width
    gcongr

end ThinMatmul.BudgetTransfer.Flat
