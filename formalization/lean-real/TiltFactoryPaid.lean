import SeedPaid

/-! A single threshold works simultaneously for all admissible tilts,
all active rational aspects and all depths of the outer search. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
variable {n d N L C t M : ℕ}

def choice (j : Fin (n+1)) (M : ℕ) := policy j.val n n M

theorem choice_eq (j : Fin (n+1)) (h : M^2 ≤ n) : (choice j M).M n = M := by
  simp [choice,policy,h]

abbrev trace (hn : 513 ≤ n) (d : ℕ) (j : Fin (n+1)) (M : ℕ) :=
  Adaptive.traces hn d (choice j M)

structure Marks (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) (M : ℕ) : Prop where
  paid : CoreResult L (trace hn d j M)
  est : DimensionsAt (Grid.point n j) L (trace hn d j M)
  fin : ∀ i, (plans (trace hn d j M) i).financed 29 L n d
  fit : final L (trace hn d j M) 0 ≤ min (final L (trace hn d j M) 1)
      (final L (trace hn d j M) 2)

structure Paid (n t L : ℕ) : Prop where
  large : 513 ≤ n
  time : 2*(3*scaleCost L+2+1) ≤ n
  gap : 1/(n:ℝ) ≤ 1/(t:ℝ)/2
  job : ∀ j : Fin (n+1), active t j → ∀ M, M^2 ≤ n → ∀ d, Φ n ≤ d → d ≤ n^5 →
    Marks large d L j M
  scores : ∀ j : Fin (n+1), active t j → ∀ d, Φ n ≤ d → d ≤ n^5 →
    ∀ l ps, l++ps = ActualGains.pairs n → ∀ i,
      ((IntegerChoice.run [false,true] false n (weights j.val n) ps).num i).natAbs ≤ 2*n*2^(3*d)

theorem prepare_paid (hl : 184921 ≤ L) (ht : 2 ≤ t) :
    ∃ N, ∀ n ≥ N, Paid n t L := by
  obtain ⟨T,w⟩ := Flat.prepare_paid hl ht
  have hp : 0 < t := by omega
  have a : 0 < 1/(t:ℝ) := by positivity
  have b : 1/(t:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
  obtain ⟨U,v⟩ := thin_witness (δ:=1/(t:ℝ)/2) (by positivity) (by linarith) hl
  refine ⟨max T U,?_⟩
  intro n large
  have w₀ := w n (by omega)
  have hn := w₀.large
  have np : 0 < n := by omega
  have raw (j : Fin (n+1)) (row : active t j) :=
    let cast := (active_iff hp np j).mp row
    v n (by omega) j.val n np (Nat.le_of_lt_succ j.isLt) cast.1 cast.2 hn
  refine ⟨hn,w₀.time,w₀.gap,?_,?_⟩
  · intro j row M hm d hd hu
    obtain ⟨paid,est,fin,fit,_⟩ := (raw j row M hm).2 d hd hu
    exact ⟨paid,est,fin,fit⟩
  · intro j row d hd hu
    exact ((raw j row 0 (by simp)).2 d hd hu).2.2.2.2

variable {hn : 513 ≤ n} {j : Fin (n+1)}

def plan (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j M) : Packed L (trace hn d j M) false :=
  let z := choice j M
  let v := LiveCap.Computed.Storage.cached hn (by rw [Nat.mul_assoc]; exact hd) hu z
  ⟨v.1,by omega,g.paid,by simp⟩

theorem timed (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j M) :
    LiveCap.Timed (choice j M) (plan hl hd hu g).path.built.path :=
  (LiveCap.Computed.Storage.cached hn (by rw [Nat.mul_assoc]; exact hd) hu (choice j M)).2.1

def padding {μ : ℕ} (a : Three n d μ) :=
  Select.padding (lengthAt n a.lists) n (2^maxBits n)

theorem reserve (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (p : choices n) :
    let a := trace hn d j M
    Reserved n (2^maxBits n) (lengthAt n a.lists) p.val
      (IntegralPlain.chosen a p) (padding a p) :=
  (order_code _ hn ((choice j M).hm n) (by rw [Nat.mul_assoc]; exact hd) hu).1 p

end ThinMatmul.BudgetTransfer.Flat.Tilt
