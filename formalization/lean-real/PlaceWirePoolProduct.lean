import PlaceWireLedger

/-! Compute pooled dimensions from the jobs, evaluating every power
by a linear chain of multiplications. The charge uses operand widths
even when the result of a division is much smaller. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
open PackedBranch (Job inputs outputs)
variable {P S W B k x : ℕ} {jobs : List Job}

def multiply (a b : ℕ) : Invoice ℕ :=
  ⟨a*b,16*(a.log2+b.log2+8)^2⟩
def unitPrice (W : ℕ) := 16*(W+W+8)^2+16

theorem mul_price {a b : ℕ} (h : a ≤ 2^W) (g : b ≤ 2^W) :
    (multiply a b).bits + 16 ≤ unitPrice W := by
  have l := log_le h
  have r := log_le g
  unfold multiply unitPrice
  simp only
  gcongr

def power (x : ℕ) : ℕ → Invoice ℕ
  | 0 => ⟨1,4⟩
  | j+1 =>
    let t := power x j
    let q := multiply t.value x
    ⟨q.value,t.bits+q.bits+16⟩

theorem power_eq (x k : ℕ) : (power x k).value = x^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [power,multiply,ih,pow_succ]

theorem power_le (hx : x ≤ P) (hk : k ≤ S) :
    (power x k).value ≤ 2^(P*S) := by
  rw [power_eq,pow_mul]
  exact (Nat.pow_le_pow_left (hx.trans Nat.lt_two_pow_self.le) _).trans
    (Nat.pow_le_pow_right (by positivity) hk)

theorem power_cost (hx : x ≤ P) (hk : k ≤ S) (big : P+P*S ≤ W) :
    (power x k).bits ≤ 4+k*unitPrice W := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    have t := ih (by omega)
    have h : (power x k).value ≤ 2^W := (power_le hx (by omega : k ≤ S)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have g : x ≤ 2^W := (hx.trans (by omega : P ≤ W)).trans Nat.lt_two_pow_self.le
    have e := mul_price h g
    rw [power,Nat.succ_mul k]
    dsimp only
    omega

def digits (l : List Job) := mass (l.map Job.batch)

def factorsAt (i : Fin 3) : List Job → Invoice (ℕ × ℕ)
  | [] => ⟨(1,1),4⟩
  | j::l =>
    let t := factorsAt i l
    let f := power (j.p+1) j.batch.s
    let g := power (j.p+2) (j.batch.s-j.batch.k)
    let h := i = j.batch.held
    let a := multiply (if h then f.value else 1) t.value.1
    let b := multiply (if h then g.value else 1) t.value.2
    ⟨(a.value,b.value),t.bits+f.bits+g.bits+a.bits+b.bits+
      16*(j.p.log2+j.batch.s.log2+8)^2+32⟩

theorem factorsAt_eq (i : Fin 3) (l : List Job) :
    (factorsAt i l).value = (inputs l i,outputs l i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [factorsAt,power_eq,multiply,ih]
    rfl

def Narrow (P : ℕ) (l : List Job) := ∀ j ∈ l, j.p+3 ≤ P

theorem factors_bound (i : Fin 3) (h : Narrow P jobs) :
    (factorsAt i jobs).value.1 ≤ 2^(P*digits jobs) ∧
    (factorsAt i jobs).value.2 ≤ 2^(P*digits jobs) := by
  induction jobs with
  | nil => simp [factorsAt,digits,mass]
  | cons j l ih =>
    have hj := h j List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
    have f := power_le (by omega : j.p+1 ≤ P) (le_refl j.batch.s)
    have g := power_le (by omega : j.p+2 ≤ P) (Nat.sub_le j.batch.s j.batch.k)
    have one : 1 ≤ 2^(P*j.batch.s) := Nat.two_pow_pos _
    rw [show digits (j::l) = j.batch.s + digits l from rfl,Nat.mul_add,pow_add]
    simp only [factorsAt,multiply]
    exact ⟨Nat.mul_le_mul (by split <;> assumption) a,
      Nat.mul_le_mul (by split <;> assumption) b⟩

private theorem ite_le {a b c₀ : ℕ} {c : Prop} [Decidable c] (ha : a ≤ c₀) (hb : b ≤ c₀) :
    (if c then a else b) ≤ c₀ := by split <;> assumption

theorem factor_cost (i : Fin 3) (h : Narrow P jobs) (hs : digits jobs ≤ S)
    (big : P+P*S+S ≤ W) :
    (factorsAt i jobs).bits ≤ 4+(2*digits jobs+5*jobs.length)*unitPrice W := by
  induction jobs with
  | nil => simp [factorsAt,digits,mass]
  | cons j l ih =>
    have hj := h j List.mem_cons_self
    have hl : Narrow P l := fun k hk => h k (List.mem_cons_of_mem _ hk)
    rw [show digits (j::l) = j.batch.s + digits l from rfl] at hs ⊢
    have js : j.batch.s ≤ S := by omega
    have f := power_cost (by omega : j.p+1 ≤ P) js (by omega : P+P*S ≤ W)
    have g := power_cost (by omega : j.p+2 ≤ P) ((Nat.sub_le _ j.batch.k).trans js)
      (by omega : P+P*S ≤ W)
    have top : 2^(P*S) ≤ 2^W := Nat.pow_le_pow_right (by decide) (by omega)
    have cap : 2^(P*digits l) ≤ 2^W :=
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left P (by omega : digits l ≤ S))).trans top
    have a := (power_le (by omega : j.p+1 ≤ P) js).trans top
    have b := (power_le (by omega : j.p+2 ≤ P) ((Nat.sub_le _ j.batch.k).trans js)).trans top
    have one : 1 ≤ 2^W := Nat.two_pow_pos _
    have left := mul_price (ite_le (c:=i=j.batch.held) a one)
      ((factors_bound i hl).1.trans cap)
    have right := mul_price (ite_le (c:=i=j.batch.held) b one)
      ((factors_bound i hl).2.trans cap)
    have hp := (Nat.log2_le_self j.p).trans (show j.p ≤ W by omega)
    have hq := (Nat.log2_le_self j.batch.s).trans (show j.batch.s ≤ W by omega)
    have checks : 16*(j.p.log2+j.batch.s.log2+8)^2+16 ≤ unitPrice W := by
      unfold unitPrice; gcongr
    have r₀ := ih hl (by omega)
    have k := Nat.mul_le_mul_right (unitPrice W) (Nat.sub_le j.batch.s j.batch.k)
    have oneFee : 16 ≤ unitPrice W := Nat.le_add_left ..
    rw [factorsAt,List.length_cons]
    dsimp only
    rw [show (2*(j.batch.s+digits l)+5*(l.length+1))*unitPrice W =
      (2*digits l+5*l.length)*unitPrice W + 2*(j.batch.s*unitPrice W)+5*unitPrice W by ring]
    omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool
