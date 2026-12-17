import TiltFactoryTurnCost
import TiltFactoryGroups

/-! A single balance pass suffices. The three rank tapes consume it in
the same order but start with different population counts. The result
has the original group boundaries and all zero-sized batches. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 6600
namespace ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
open ShortListScale
open ThinMatmul.Dyadic (Pair level)
open Sweep.Trial (unitCost divCost)
open Cascade.Compile (Poly)
variable {n j M d q N : ℕ}

/-- Additional allowance for finding two floor cube ratios by testing
at most d+1 cubes each, forming the mesh of at most n+2 intervals,
reversing the tape, and cutting three streams of four batches per pair.
The division scale includes all candidate cubes and pair indices. -/
def overhead (z : ℕ) := 1024*(z+4)^3*divCost ((z+4)^5)

structure Issued where
  tags : Tape
  lists : SingleRun.Lists
  fee : ℕ

def prepare (n j M d : ℕ) : Issued :=
  let a := calendar (level n) n
  let c := build n j a.1
  let tape := c.rows.reverse
  let run := fun s => walk n M tape ⟨s,0,0⟩
  let x := run (SingleRun.first n d)
  let y := run (SingleRun.second n d)
  let z := run (SingleRun.last n d)
  let cuts := lengths n
  ⟨c.rows,grouped cuts x.1 ++ grouped cuts y.1 ++ grouped cuts z.1,
    a.2+c.cost+x.2+y.2+z.2+overhead (n+d+2^n)⟩

theorem choose (n j M d : ℕ) :
    (fun q => find q (prepare n j M d).tags) = IntegerChoice.binary j n n := by
  simp only [prepare,calendar_eq]
  exact binary_eq n j

theorem prepare_eq (hn : 513 ≤ n) (hm : M^2 ≤ n) (d : ℕ) (j : Fin (n+1)) :
    (prepare n j M d).lists = (trace hn d j M).lists := by
  simp only [prepare,calendar_eq]
  exact congrArg₂ (· ++ ·)
    (congrArg₂ (· ++ ·) (replay_groups hn hm j (SingleRun.first n d))
      (replay_groups hn hm j (SingleRun.second n d)))
    (replay_groups hn hm j (SingleRun.last n d))

theorem prepare_zero (hn : 513 ≤ n) (d : ℕ) (j : Fin (n+1)) :
    (prepare n j 0 d).lists = (script hn d j).lists := by
  rw [prepare_eq hn (by simp)]
  have eq := (adaptive_eq n j 0).symm.trans (zero_eq n j)
  unfold trace choice script
  rw [eq]
  rfl

def charge (N : ℕ) :=
  4+N*dayLimit N+buildLimit N+oneRun N+oneRun N+oneRun N+overhead (N+N+N)

theorem charge_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun z => charge (f z)) :=
  let c := Poly.constant
  let x := ((h.add h).add h).add (c 4)
  let p := (c 4).add (h.mul (day_poly h))
  let r := oneRun_poly h
  (((p.add (buildLimit_poly h)).add r).add r).add r |>.add
    (((c 1024).mul (x.power 3)).mul (div_poly (x.power 5)))

theorem prepare_bound (a : Admitted n j q N) (hm : M^2 ≤ n) (low : n ≤ d) (hi : d ≤ q) :
    (prepare n j M d).fee ≤ charge N := by
  have hn := a.large
  have qn : q ≤ N := (Nat.le_mul_of_pos_left _ (by omega : 0<n)).trans
    (Nat.lt_two_pow_self.le.trans a.guard)
  have big : d ≤ N := hi.trans qn
  have size := (SingleRun.partition (by omega : 8 ≤ n) low).total
  have one := replay_cost a hm (by omega : SingleRun.first n d ≤ 2*N)
  have two := replay_cost a hm (by omega : SingleRun.second n d ≤ 2*N)
  have three := replay_cost a hm (by omega : SingleRun.last n d ≤ 2*N)
  have overhead_le : overhead (n+d+2^n) ≤ overhead (N+N+N) := by
    have e := Nat.add_le_add (Nat.add_le_add a.small big) a.length
    unfold overhead
    apply Nat.mul_le_mul
    · gcongr
    · apply div_mono
      gcongr
  simp only [prepare,calendar_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    ((calendar_le a.length a.lv).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ a.small) _)) a.paid) one) two) three) overhead_le

end ThinMatmul.BudgetTransfer.Flat.Tilt.Balance
