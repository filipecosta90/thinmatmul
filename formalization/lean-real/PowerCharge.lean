import PowerPrecise
import RamScoreRat
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale IntegralPlain SmoothOrders IntegralAlgebra StoppedList
open WindowPower RationalStop.Integer
variable {n q d C t k I x y N D m : ℕ}
set_option maxHeartbeats 1200000

theorem Data.uniform_charge (a : Data I x y k m) (v : a.Valid n d C) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d) (s : Fits I x y k)
    (room : 2^(n*q) ≤ N) (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (fallback : Input (I^t) (x^t) (y^t)) :
    a.charge n d t fallback ≤ testFee C D N := by
  obtain ⟨sm,ht,le⟩ := guarded_power p room
  have dp : d ≤ N := by
    have t0 := p.positive.2.1
    have dq : d ≤ q := by
      rw [p.length]
      exact (ScanCost.cutoff_le_iff t0).mpr (Nat.le_mul_of_pos_right _ t0)
    exact dq.trans (Nat.lt_two_pow_self.le.trans sm)
  have h := a.slots_room v p sm sizes
  have e := (Nat.le_self_pow p.positive.2.1.ne' _).trans h
  have sl := (FixedTests.fits a.layout.slots).trans e
  have ne := (a.interval_bounds v hn hc le).1
  have top : RamScore.cap n d C a.layout.slots.entries.length ≤ precision C D N := by
    change RamScore.cap n d C a.layout.slots.size ≤ _
    unfold RamScore.cap precision
    dsimp only
    gcongr
  have off := RamScore.offset n d C a.layout.slots.entries.length p.positive.1
  have bw : bits a.layout.slots (a.scores n d) t ≤
      scoreBits (RamScore.cap n d C a.layout.slots.entries.length)
        a.layout.slots.size a.bs.length t := by
    apply score_width a.layout.slots t n a.bs off
    intro b hb sign i hi
    have g := v.grades (RationalStop.real b) (List.mem_map_of_mem hb)
    have v₁ := RamScore.limits p.positive.1 g (a.tau_bound v b hb) i hi sign
    exact ⟨v₁.1,v₁.2.1⟩
  have width : bits a.layout.slots (a.scores n d) t ≤ widthBound C D N := by
    refine bw.trans ?_
    unfold widthBound scoreBits axisBits
    gcongr
  exact Nat.mul_le_mul (a.uniform_tests v hn hc p s room sizes fallback)
    (Nat.add_le_add (Nat.succ_le_succ ht) (Nat.pow_le_pow_left width 2))

end ThinMatmul.BudgetTransfer.Flat
