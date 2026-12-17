import PowerStop

/-! Separate the cost of testing the actual surviving branches from
the widths of the score entries stored at one depth. -/
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra StoppedList
open Cascade.Compile RationalStop.Integer
variable {n q d C t k I x y N D m : ℕ}
set_option maxHeartbeats 1300000

def testsCap (C D N : ℕ) :=
  let w := N^(D+(D+D)+4*C+1)
  let paths := N^(D+(D+D)+(3*C+2)) * N^(PathCount.factor (C+C) C)
  4*(C*N)*w^4 + 2*N^(3*C+2)*w^4 + N^C*paths*(4*(C*N)*w^3)

theorem testsCap_poly (C D : ℕ) : Poly (testsCap C D) := by
  have h := Poly.linear
  have r := (Poly.constant 4).mul ((Poly.constant C).mul h)
  have v := h.power (D+(D+D)+4*C+1)
  have p := (h.power (D+(D+D)+(3*C+2))).mul (h.power (PathCount.factor (C+C) C))
  exact ((r.mul (v.power 4)).add (((Poly.constant 2).mul (h.power (3*C+2))).mul
    (v.power 4))).add (((h.power C).mul p).mul (r.mul (v.power 3)))

theorem Data.uniform_tests (a : Data I x y k m) (v : a.Valid n d C) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (room : 2^(n*q) ≤ N) (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (fallback : Input (I^t) (x^t) (y^t)) :
    a.testWork n d t fallback ≤ testsCap C D N := by
  let slots := a.layout.slots
  let T := records slots t (ratio n d) n a.bs
  let w := (FixedTests.base slots)^t
  have startup : (T.map fun p => ops p.yes + ops p.no).sum ≤ 4*a.bs.length*w^4 := by
    unfold T
    rw [records,book_ops]
    simpa only [List.length_map] using FixedTests.polynomial slots t
      (a.bs.map (panel slots (ratio n d) n))
  have step : lookupCost T ≤ 4*a.bs.length*w^3 := by
    simpa only [T,records,List.length_map] using FixedTests.query slots t
      (a.bs.map (panel slots (ratio n d) n))
  obtain ⟨sm,_,le⟩ := guarded_power p room
  have paths := (a.live_paths v p fallback).2.trans
    (Nat.mul_le_mul (v.steps.trans (Nat.pow_le_pow_left le C))
      (Nat.mul_le_mul (a.ranks v p s sm sizes)
        (show 2^(PathCount.factor (C+C) C*q) ≤ N^(PathCount.factor (C+C) C) by
          rw [mul_comm,pow_mul];exact Nat.pow_le_pow_left sm _)))
  have table := a.slots_room v p sm sizes
  obtain ⟨bl,vis⟩ := a.interval_bounds v hn hc le
  have cache := FixedTests.cache_reads slots t (ratio n d) n a.bs
  unfold testsCap
  refine Nat.add_le_add (Nat.add_le_add (startup.trans ?_) (cache.trans ?_))
    (Nat.mul_le_mul paths (step.trans ?_))
  all_goals
    dsimp only [w,slots]
    gcongr

end ThinMatmul.BudgetTransfer.Flat
