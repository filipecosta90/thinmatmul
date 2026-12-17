import BudgetTransfer
import ThinMatmul.WideList
import ThinMatmul.RunClockGroups

/-! Dimensions and traces of the tensor power in Appendix H. -/
namespace ThinMatmul.BudgetTransfer
open ShortListScale ScanCost WideList
open Population (r ell)
open SingleRun
noncomputable section
variable {n q d t I x y k : ℕ} {A : ℝ}

def copies (n q : ℕ) := cutoff q (n^5)
def depth (n q : ℕ) := cutoff q (copies n q)

theorem parameters (hn : 513 ≤ n) (hq : Φ n ≤ q) :
    Parameters n (Φ n) q (copies n q) (depth n q) := by
  have b := BlockVariance.parameters hn
  refine ⟨by omega,?_,?_,hq,rfl,rfl⟩
  · exact Nat.le_mul_of_pos_right _ (by omega : 0 < BlockVariance.sigma n)
  · calc
      _ ≤ 2*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b.2.2)
      _ ≤ (n*n)*(n*n) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = _ := by ring

theorem roots (P : Parameters n (Φ n) q t d) :
    n*r n*ell n ≤ d ∧ d ≤ n^5 := by
  rw [mul_assoc]
  exact ⟨P.shapes.1,P.shapes.2.1⟩

/-- The same real shape conditions at one factor, with d in place of q.
The leading terms come from the symmetric choice of gains. -/
theorem powered (hn : 513 ≤ n) (P : Parameters n (Φ n) q t d) (ha : 0 ≤ A)
    (s : Shape n d I x y k A) :
    Shape n q (I^t) (x^t) (y^t) (k^t) (3*A+2) := by
  obtain ⟨_,_,h,lt,nt,_⟩ := P.shapes
  have qd : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast h
  have next : (d:ℝ)*t ≤ q+(t:ℝ) := by exact_mod_cast lt.le
  have last : (t:ℝ)*n ≤ 2*q := by exact_mod_cast nt
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have tn := le_mul_of_one_le_right (Nat.cast_nonneg t) one
  have three : (d:ℝ)*t ≤ 3*q := by linarith
  have nd : (n:ℝ)*(d*t:ℝ) ≤ n*(q:ℝ)+2*q := by
    linarith only [mul_le_mul_of_nonneg_left next (Nat.cast_nonneg n),last]
  have nd' := mul_le_mul_of_nonneg_left qd (Nat.cast_nonneg n)
  have ad := mul_le_mul_of_nonneg_left three ha
  have qp := Nat.cast_nonneg (α := ℝ) q
  have sc := scale_one hn
  have b := mul_le_mul_of_nonneg_right ad (zero_le_one.trans sc)
  have hq := mul_le_mul_of_nonneg_right qp (zero_le_one.trans sc)
  obtain ⟨pos,nz,fit,num,row,col,w⟩ := s
  obtain ⟨hx,hy⟩ := le_min_iff.mp fit
  refine ⟨pow_pos pos _,pow_pos nz _,
    le_min (Nat.pow_le_pow_left hx _) (Nat.pow_le_pow_left hy _),?_,?_,?_,?_⟩
  all_goals rw [Nat.cast_pow,Real.logb_pow]
  · linarith only [b,hq,mul_le_mul_of_nonneg_left num (Nat.cast_nonneg t)]
  · linarith only [ad,nd,mul_le_mul_of_nonneg_left row (Nat.cast_nonneg t)]
  · linarith only [ad,nd,mul_le_mul_of_nonneg_left col (Nat.cast_nonneg t)]
  · linarith only [ad,nd',qp,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg t)]

/-- Choose an actual rank history for a specified sequence of moves.
Only the batch lengths matter in the order calculation. -/
def firstRanks : (l : List PackedHistory.Batch) → PackedHistory.History l
  | [] => ()
  | b::bs => (⟨0,PackedHistory.bin_pos b.fit⟩,firstRanks bs)

def traces (hn : 513 ≤ n) (d : ℕ) (chooseZ : Dyadic.Pair → Bool) : Three n d 0 :=
  let c : RunClock.Config := ⟨n,0,chooseZ⟩
  let run := fun s => c.runTrace (show 257 ≤ n by omega) (by change 0^2 ≤ n; simp) s
    (firstRanks (c.run s))
  ⟨run (first n d),run (second n d),run (last n d)⟩

end
end ThinMatmul.BudgetTransfer
