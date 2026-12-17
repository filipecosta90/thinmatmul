import ThinMatmul.ReaderSwapGrowth

/-!
# Total rounding loss

The estimates count the actual number of indices discarded at each
rounding. With the initial size N^92, every denominator stays at least
N^91. Thus the sum of the relative losses is bounded by the total
discarded count divided by N^91.
-/

namespace ThinMatmul.ReaderSwap
variable {n r v N : Nat}

def loss (second active : Bool) (n v : Nat) :=
  if active then v - rounded second n v else 0

theorem loss_bound (hn : 0 < n) (h : n+1 ≤ 2*r) (second active : Bool) (v : Nat) :
    loss second active n v ≤ 16*r^3 := by
  unfold loss
  split
  · have le := Nat.le_trans (chunk_bound second n) (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_left h 3))
    rw [Nat.mul_pow] at le
    have := round_loss hn second v
    omega
  · omega

theorem update_lower (hn : 0 < n) (second branch active : Bool) (v : Nat) :
    v ≤ update second branch active n v + loss second active n v := by
  cases active with
  | false => exact Nat.le_refl _
  | true =>
    have h := update_exact (n := n) second branch v
    dsimp only at h
    have g : rounded second n v ≤ update second branch true n v := by
      split at h
      · apply Nat.le_of_mul_le_mul_right _ hn
        rw [h]
        exact Nat.mul_le_mul_left _ (by omega)
      · exact Nat.le_of_eq h.symm
    simp only [loss,↓reduceIte]
    omega

def Pair.losses (cfg : Pair) (n v : Nat) :=
  let b := cfg.firstReads && cfg.useFirst
  let c := secondReads cfg.firstReads cfg.firstExchange && cfg.useSecond
  let w := update false cfg.firstExchange b n v
  loss false b n v + loss true c n w

theorem pair_losses (hn : 0 < n) (h : n+1 ≤ 2*r) (cfg : Pair) (v : Nat) :
    cfg.losses n v ≤ 32*r^3 ∧ v ≤ cfg.apply n v + cfg.losses n v := by
  let b := cfg.firstReads && cfg.useFirst
  let c := secondReads cfg.firstReads cfg.firstExchange && cfg.useSecond
  let w := update false cfg.firstExchange b n v
  have := loss_bound hn h false b v
  have := loss_bound hn h true c w
  have := update_lower hn false cfg.firstExchange b v
  have := update_lower hn true cfg.secondExchange c w
  change loss false b n v + loss true c n w ≤ 32*r^3 ∧
    v ≤ update true cfg.secondExchange c n w + (loss false b n v + loss true c n w)
  omega

def intervalLoss (cfg : Nat → Pair) (base : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | len+1, v => (cfg len).losses (base+len) v +
      intervalLoss cfg base len ((cfg len).apply (base+len) v)

theorem interval_losses (cfg : Nat → Pair) (base len v : Nat) (h : 0 < base)
    (hb : base ≤ r) (hl : len ≤ base) :
    intervalLoss cfg base len v ≤ 32*r^3*len ∧
      v ≤ interval cfg base len v + intervalLoss cfg base len v := by
  induction len generalizing v with
  | zero => simp [interval,intervalLoss]
  | succ k ih =>
    have := pair_losses (n := base+k) (r := r) (by omega) (by omega) (cfg k) v
    have := ih ((cfg k).apply (base+k) v) (by omega)
    rw [intervalLoss,interval,Nat.mul_succ]
    omega

def windowLoss (cfg : Nat → Nat → Pair) (bases : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => windowLoss cfg bases v k +
      intervalLoss (cfg k) (bases k) (bases k) (window cfg bases v k)

theorem window_losses (cfg : Nat → Nat → Pair) (bases : Nat → Nat)
    (h : ∀ k, 0 < bases k) (hb : ∀ k, bases k ≤ r) (v len : Nat) :
    windowLoss cfg bases v len ≤ 32*r^4*len ∧
      v ≤ window cfg bases v len + windowLoss cfg bases v len := by
  induction len with
  | zero => simp [windowLoss,window]
  | succ k ih =>
    have b := interval_losses (cfg k) (bases k) (bases k) (window cfg bases v k)
      (h k) (hb k) (Nat.le_refl _)
    have c := Nat.mul_le_mul_left (32*r^3) (hb k)
    rw [Nat.mul_assoc 32 (r^3) r,← Nat.pow_succ] at c
    change 32*r^3*bases k ≤ 32*r^4 at c
    rw [windowLoss,window,Nat.mul_succ]
    omega

theorem initial_bound (hN : 2 ≤ N) (hr : r ≤ N) (l : Nat) (hl : l ≤ N) :
    32*r^4*l ≤ N^10 := by
  have h₁ : 32 ≤ N^5 := Nat.pow_le_pow_left hN 5
  have h₂ := Nat.pow_le_pow_left hr 4
  have h₃ := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) hl
  exact Nat.le_trans h₃ (Nat.le_of_eq (by rw [← Nat.pow_add,← Nat.pow_succ]))

theorem window_budget (cfg : Nat → Nat → Pair) (bases : Nat → Nat)
    (h : ∀ k, 0 < bases k) (hb : ∀ k, bases k ≤ r) (hN : 2 ≤ N)
    (hr : r ≤ N) (l : Nat) (hl : l ≤ N) :
    N^91 ≤ window cfg bases (N^92) l ∧
    N^80 * windowLoss cfg bases (N^92) l < N^91 := by
  have w := window_losses cfg bases h hb (N^92) l
  have e := Nat.le_trans w.1 (initial_bound hN hr l hl)
  constructor
  · have b := Nat.mul_le_mul_left (N^91) hN
    have c : N^10 ≤ N^91 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [← Nat.pow_succ] at b
    change N^91*2 ≤ N^92 at b
    omega
  · apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ e)
    rw [← Nat.pow_add]
    exact Nat.pow_lt_pow_right hN (by decide)

theorem global_budget (hN : 2 ≤ N) (d boxes : Nat) (hd : d ≤ N^5)
    (hb : boxes ≤ 4*d*N) : N^50 * (boxes * N^10) < N^91 := by
  have h4 : 4 ≤ N^2 := Nat.pow_le_pow_left hN 2
  have b := Nat.le_trans hb (Nat.mul_le_mul_right N (Nat.mul_le_mul h4 hd))
  rw [← Nat.pow_add,← Nat.pow_succ] at b
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ b))
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_lt_pow_right hN (by decide)

end ThinMatmul.ReaderSwap
