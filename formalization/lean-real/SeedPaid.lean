import SeedInput
import ClockBill
import LiveTables

/-! The common grid is enumerated with integer inequalities. The
header is determined before any reader is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
variable {n d N L C t : ℕ}


structure Marks (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) : Prop where
  paid : CoreResult L (script hn d j)
  est : DimensionsAt (Grid.point n j) L (script hn d j)
  fin : ∀ i, (plans (script hn d j) i).financed 29 L n d
  fit : final L (script hn d j) 0 ≤ min (final L (script hn d j) 1)
      (final L (script hn d j) 2)

structure Paid (n t L : ℕ) : Prop where
  large : 513 ≤ n
  time : 2*(3*scaleCost L+2+1) ≤ n
  gap : 1/(n:ℝ) ≤ 1/(t:ℝ)/2
  job : ∀ j : Fin (n+1), active t j → ∀ d, Φ n ≤ d → d ≤ n^5 → Marks large d L j

theorem Paid.ready (u : Paid n t L) (hl : 184921 ≤ L) : Prepared n t L := by
  refine ⟨u.large,u.time,u.gap,?_⟩
  intro j h d hd hu
  obtain ⟨paid,est,fin,fit⟩ := u.job j h d hd hu
  exact from_script hl u.large hd hu j paid est fin fit

theorem prepare_paid (hl : 184921 ≤ L) (ht : 2 ≤ t) :
    ∃ N, ∀ n ≥ N, Paid n t L := by
  have hp : 0 < t := by omega
  have a : 0 < 1/(t:ℝ) := by positivity
  have b : 1/(t:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
  obtain ⟨T,w⟩ := thin_witness (δ:=1/(t:ℝ)/2) (by positivity) (by linarith) hl
  refine ⟨max (max T (2*t)) (max 513 (2*(3*scaleCost L+2+1))),?_⟩
  intro n large
  have hn : 513 ≤ n := by omega
  have np : 0 < n := by omega
  refine ⟨hn,by omega,?_,?_⟩
  · have low : 2*(t:ℝ) ≤ n := by exact_mod_cast (show 2*t ≤ n by omega)
    field_simp
    linarith
  intro j row d hd hu
  have cast := (active_iff hp np j).mp row
  have pr := w n (by omega) j.val n np (Nat.le_of_lt_succ j.isLt) cast.1 cast.2 hn
    0 (by simp)
  have eq : policy j.val n n 0 = Adaptive.zero (binary j.val n n) := by
    simp [policy,Adaptive.zero]
  dsimp only at pr
  rw [eq] at pr
  obtain ⟨paid,est,fin,fit,_⟩ := pr.2 d hd hu
  exact ⟨paid,est,fin,fit⟩


variable {hn : 513 ≤ n} {j : Fin (n+1)}

def route (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j) : Packed L (script hn d j) false :=
  let z := Adaptive.zero (binary j n n)
  let v := LiveCap.Computed.Storage.cached hn (by rw [Nat.mul_assoc]; exact hd) hu z
  ⟨v.1,by omega,g.paid,by simp⟩

theorem route_timed (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j) :
    LiveCap.Timed (Adaptive.zero (binary j n n)) (route hl hd hu g).path.built.path :=
  (LiveCap.Computed.Storage.cached hn (by rw [Nat.mul_assoc]; exact hd) hu (Adaptive.zero (binary j n n))).2.1

def padding (a : Three n d 0) :=
  Select.padding (lengthAt n a.lists) n (2^maxBits n)

theorem reserve (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (a : Three n d 0) (hn : 513 ≤ n) (p : choices n) :
    Reserved n (2^maxBits n) (lengthAt n a.lists) p.val
      (IntegralPlain.chosen a p) (padding a p) :=
  (order_code a hn (by simp) (by rw [Nat.mul_assoc]; exact hd) hu).1 p

end ThinMatmul.BudgetTransfer.Flat
