import ThinMatmul.ReaderSwapRoute

/-!
# Growth and rounding of the shared indices

Each pair has exactly one growing move. Its ideal multiplier is u/(u−1).
The dyadic product is 2. The same upper bound holds for any individual
shared index over a dyadic interval, allowing skipped moves and rounding.
-/

namespace ThinMatmul.ReaderSwap
variable {n v : Nat} {second branch : Bool}

theorem chunk_bound (second : Bool) (n : Nat) : chunk second n ≤ 2*(n+1)^3 := by
  have h : p second n + 1 ≤ 2*(n+1) := by
    have := rows second n
    unfold p
    omega
  have le := Nat.mul_le_mul (Nat.mul_le_mul h (show n ≤ n+1 by omega)) (rows second n)
  unfold chunk a0
  exact Nat.le_trans le (Nat.le_of_eq (by grind))

def grows (second branch : Bool) := second || !branch

def secondReads (firstReads firstExchange : Bool) := !firstReads || firstExchange

theorem once (firstReads firstExchange secondExchange : Bool) :
    ((if firstReads && grows false firstExchange then 1 else 0) +
      (if secondReads firstReads firstExchange && grows true secondExchange then 1 else 0)) = 1 := by
  cases firstReads <;> cases firstExchange <;> rfl

/-- An index can be used on either move, on both or on neither. -/
def update (second branch active : Bool) (n v : Nat) :=
  if active then next second branch n (rounded second n v) else v

theorem update_exact (second branch : Bool) (v : Nat) :
    let w := update second branch true n v
    let u := rounded second n v
    if grows second branch then w*n = u*(n+1) else w = u := by
  have h := growth (round_divides second branch n v)
  cases second <;> cases branch <;> exact h

theorem update_le (hn : 0 < n) (second branch active : Bool) (v : Nat) :
    update second branch active n v*n ≤ v*(n+1) := by
  cases active with
  | false => simp [update,Nat.mul_succ]
  | true =>
    have h := update_exact (n := n) second branch v
    have le := (round_loss hn second v).1
    dsimp only at h
    split at h
    · rw [h]
      exact Nat.mul_le_mul_right _ le
    · rw [h]
      exact Nat.mul_le_mul le (by omega)

theorem update_skip (hn : 0 < n) (second branch active : Bool) (v : Nat)
    (h : ¬ (active && grows second branch)) :
    update second branch active n v ≤ v := by
  cases active with
  | false => exact Nat.le_refl _
  | true =>
    have e := update_exact (n := n) second branch v
    dsimp only at e
    rw [ite_eq_right (by simpa using h)] at e
    rw [e]
    exact (round_loss hn second v).1

structure Pair where
  firstReads : Bool
  firstExchange : Bool
  secondExchange : Bool
  useFirst : Bool
  useSecond : Bool

def Pair.apply (cfg : Pair) (n v : Nat) :=
  let w := update false cfg.firstExchange (cfg.firstReads && cfg.useFirst) n v
  update true cfg.secondExchange (secondReads cfg.firstReads cfg.firstExchange && cfg.useSecond) n w

theorem pair_bound (hn : 0 < n) (cfg : Pair) (v : Nat) :
    cfg.apply n v*n ≤ v*(n+1) := by
  let b := cfg.firstReads && cfg.useFirst
  let c := secondReads cfg.firstReads cfg.firstExchange && cfg.useSecond
  let w := update false cfg.firstExchange b n v
  by_cases h : b && grows false cfg.firstExchange
  · have no : ¬ (c && grows true cfg.secondExchange) := by
      simp [b,grows] at h
      simp [c,secondReads,h.1.1,h.2]
    exact Nat.le_trans (Nat.mul_le_mul_right n (update_skip hn _ _ _ w no))
      (update_le hn _ _ _ v)
  · exact Nat.le_trans (update_le hn _ _ c w)
      (Nat.mul_le_mul_right (n+1) (update_skip hn _ _ b v h))

def product (base len : Nat) := ((List.range len).map fun k => base+k).prod

theorem product_succ (base len : Nat) :
    product base (len+1) = product base len * (base+len) := by
  simp [product,List.range_succ,List.prod_append]

theorem telescope (base len : Nat) :
    product (base+1) len * base = product base len * (base+len) := by
  induction len with
  | zero => simp [product]
  | succ len ih =>
    rw [product_succ,product_succ]
    rw [Nat.mul_right_comm _ _ base,ih]
    grind

theorem dyadic_product (h : 0 < n) :
    product (n+1) n = 2 * product n n := by
  apply Nat.eq_of_mul_eq_mul_right h
  rw [telescope]
  grind

/-- Process a dyadic interval from the longest length to the shortest. -/
def interval (cfg : Nat → Pair) (base : Nat) : Nat → Nat → Nat
  | 0, v => v
  | len+1, v => interval cfg base len ((cfg len).apply (base+len) v)

theorem interval_bound (cfg : Nat → Pair) (base len v : Nat) (h : 0 < base) :
    interval cfg base len v * base ≤ v*(base+len) := by
  induction len generalizing v with
  | zero => exact Nat.le_refl _
  | succ len ih =>
    rw [interval]
    exact Nat.le_trans (ih _) (pair_bound (by omega) _ _)

theorem dyadic_bound (cfg : Nat → Pair) (base v : Nat) (h : 0 < base) :
    interval cfg base base v ≤ 2*v := by
  apply Nat.le_of_mul_le_mul_right _ h
  exact Nat.le_trans (interval_bound cfg base base v h) (Nat.le_of_eq (by grind))

def window (cfg : Nat → Nat → Pair) (bases : Nat → Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => interval (cfg k) (bases k) (bases k) (window cfg bases v k)

theorem window_bound (cfg : Nat → Nat → Pair) (bases : Nat → Nat)
    (h : ∀ k, 0 < bases k) (v len : Nat) :
    window cfg bases v len ≤ 2^len*v := by
  induction len with
  | zero => simp [window]
  | succ k ih =>
    rw [window]
    exact Nat.le_trans (dyadic_bound _ _ _ (h k))
      (Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Nat.le_of_eq (by rw [Nat.pow_succ]; grind)))

end ThinMatmul.ReaderSwap
