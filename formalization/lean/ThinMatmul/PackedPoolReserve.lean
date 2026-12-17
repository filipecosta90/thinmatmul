import ThinMatmul.PackedPoolHistory

/-!
# A single reserve for the whole group

Charge the actual number of exchanges in each block and two bits
for the entry rounding and final crop. Only the largest simultaneous
digit reservation is needed in addition to these cumulative costs.
-/
namespace ThinMatmul.PackedPool
variable {k H V B R : Nat} {x : History} {xs : List History}

def Small (k : Nat) (x : History) := ∀ a ∈ x, a.1 ≤ 2^k

def exchanges (x : History) := x.countP (fun a => a.2 == some true)

theorem digit_bound (small : Small k x) : input x ≤ 2^(k*x.length) := by
  induction x with
  | nil => exact Nat.le_of_eq (by simp [input])
  | cons a x ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul (small _ List.mem_cons_self)
      (ih fun e he => small _ (List.mem_cons_of_mem a he))

/-- All shrinkage before rounding comes from exchanges. -/
theorem exchange_loss (small : Small k x) :
    input x ≤ 2^(k*exchanges x) * output x := by
  induction x with
  | nil => simp [input,output,exchanges]
  | cons a x ih =>
    have tail := ih fun e he => small _ (List.mem_cons_of_mem a he)
    let fee := if a.2 == some true then 1 else 0
    have charge : a.1 ≤ 2^(k*fee)*width a := by
      have hp := small a List.mem_cons_self
      obtain ⟨p,b⟩ := a
      cases b with
      | none => simp [width,fee]
      | some b => cases b <;> simp [width,fee] <;> exact hp
    have split : exchanges (a::x) = exchanges x + fee := List.countP_cons
    rw [split,Nat.mul_add,Nat.pow_add]
    change a.1 * input x ≤ _ * (width a * output x)
    exact Nat.le_trans (Nat.mul_le_mul charge tail) (Nat.le_of_eq (by ac_rfl))

def fee (k : Nat) (x : History) := k*exchanges x+2

theorem block_loss (hH : 3 ≤ H) (small : Small k x) (valid : Valid x)
    (room : H*input x < V) : V ≤ 2^(fee k x)*result H V x := by
  obtain ⟨hf,hg⟩ := positive valid
  apply Nat.le_of_mul_le_mul_right _ hg
  apply Nat.le_trans (two_bits hH hf hg room)
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (exchange_loss small)))
  rw [fee,Nat.pow_add,show 2^2 = 4 by decide,result]
  exact Nat.le_of_eq (by ac_rfl)

/-- The initial reservation survives every prior block, including
any exact choice of exchange locations within its count budget. -/
def cost (k : Nat) (xs : List History) := (xs.map (fee k)).sum

def run (H : Nat) : Nat → List History → Nat
  | V, [] => V
  | V, x::xs => run H (result H V x) xs

def Fits (H B : Nat) : Nat → List History → Prop
  | _, [] => True
  | V, x::xs =>
      2^B * input x ≤ V ∧
      result H V x ≤ available V (input x) (output x) ∧
      Fits H B (result H V x) xs

theorem cost_eq (k : Nat) (xs : List History) :
    cost k xs = k*(xs.map exchanges).sum + 2*xs.length := by
  induction xs with
  | nil => simp [cost]
  | cons x xs ih =>
    change k*exchanges x + 2 + cost k xs = _
    rw [ih,List.map_cons,List.sum_cons,Nat.mul_add,List.length_cons,Nat.mul_succ]
    omega

theorem reserve (hH : 3 ≤ H) (gap : H < 2^B)
    (per : ∀ x ∈ xs, Valid x ∧ Small k x ∧ k*x.length ≤ R)
    (start : 2^(B + R + cost k xs) ≤ V) :
    Fits H B V xs ∧ 2^(B+R) ≤ run H V xs := by
  induction xs generalizing V with
  | nil =>
    exact ⟨True.intro,by simpa [cost,run] using start⟩
  | cons x xs ih =>
    obtain ⟨valid,small,bound⟩ := per x List.mem_cons_self
    have width := Nat.le_trans (digit_bound small) (Nat.pow_le_pow_right (by decide) bound)
    have enough : 2^B*input x ≤ V := by
      apply Nat.le_trans (Nat.mul_le_mul_left _ width)
      rw [← Nat.pow_add]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)) start
    obtain ⟨hf,hg⟩ := positive valid
    have room := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right gap hf) enough
    have paid := Nat.le_trans start (block_loss hH small valid room)
    have eq : B+R+cost k (x::xs) = fee k x + (B+R+cost k xs) := by
      simp only [cost,List.map_cons,List.sum_cons]; omega
    rw [eq,Nat.pow_add] at paid
    have next := Nat.le_of_mul_le_mul_left paid (Nat.pow_pos (by decide))
    obtain ⟨fit,final⟩ := ih (fun y hy => per _ (List.mem_cons_of_mem _ hy)) next
    exact ⟨⟨enough,crop_fits (by omega) hf hg room,fit⟩,final⟩

/-- Express the reserve test directly in the paper's parameters. -/
theorem paper_reserve {n ℓ b₀ r K' : Nat} (hn : 2 ≤ n) (log : n ≤ 2^ℓ)
    (large : 50*ℓ < b₀*r*ℓ^3)
    (per : ∀ x ∈ xs, Valid x ∧ Small k x ∧ k*x.length ≤ R)
    (budget : b₀*r*ℓ^3 + R + (k*(xs.map exchanges).sum + 2*xs.length) ≤ K'*b₀*r*ℓ^3) :
    Fits (n^50) (b₀*r*ℓ^3) (2^(K'*b₀*r*ℓ^3)) xs ∧
    2^(b₀*r*ℓ^3+R) ≤ run (n^50) (2^(K'*b₀*r*ℓ^3)) xs := by
  have hH : 3 ≤ n^50 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hn _)
  have gap : n^50 < 2^(b₀*r*ℓ^3) := by
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left log _)
    rw [← Nat.pow_mul,Nat.mul_comm ℓ 50]
    exact Nat.pow_lt_pow_right (by decide) large
  apply reserve hH gap per
  rw [cost_eq]
  exact Nat.pow_le_pow_right (by decide) budget

end ThinMatmul.PackedPool
