import ThinMatmul.WideList

/-!
Appendix I, the revised optimization for companion Corollary S1.3. Restrict n to
4^j. Then r=2^j and ℓ=2j, so the exact cutoff 3n²Φ is 6j·128^j.
The two closed integer inequalities below correspond to log overhead
O(x^(3/7) (log x)^(4/7)) or O(x Δ²), where x=log N and Δ=p/q.
-/
namespace ThinMatmul.Boundary
open ThinMatmul.ScanCost
variable {x p q j C w M : Nat}

def n (j : Nat) := 4^j
def phi (j : Nat) := n j * 2^j * (2*j)
def limit (j : Nat) := 3*(n j)^2 * phi j

theorem exact_limit (j : Nat) : limit j = 6*j*128^j := by
  have tw : (4^j)^2 * (4^j * 2^j) = 128^j := by
    rw [← Nat.pow_mul, Nat.mul_comm j 2, Nat.pow_mul, ← Nat.mul_pow, ← Nat.mul_pow]
  unfold limit phi n
  rw [← tw]
  grind

theorem positive (j : Nat) : 0 < n j := Nat.pow_pos (by decide)

def fits (x p q j : Nat) := limit j ≤ x ∧ p*n j ≤ q

theorem largest {P : Nat → Prop} (h : P 0) (b : Nat) (hb : ¬ P b) :
    ∃ i, P i ∧ ¬ P (i+1) := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    by_cases yes : P b
    · exact ⟨b,yes,hb⟩
    · exact ih yes

theorem choose (range : p ≤ q) : ∃ i, fits x p q i ∧ ¬ fits x p q (i+1) := by
  apply largest (b := x+1)
  · simp [fits, exact_limit,n,range]
  · intro h
    have h1 := h.1
    rw [exact_limit] at h1
    have h2 : 6*(x+1) ≤ 6*(x+1)*128^(x+1) :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    omega

theorem bitcap (low : limit j ≤ x) : j ≤ x.log2 := by
  by_cases z : j = 0
  · omega
  rw [exact_limit] at low
  have h : 2^j ≤ x := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 128) j)
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) low)
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h))).mpr h

theorem next (low : limit j ≤ x) (high : x < limit (j+1)) :
    x ≤ 768*(x.log2+1)*128^j := by
  rw [exact_limit, Nat.pow_succ] at high
  have h := Nat.mul_le_mul_right (768*128^j) (Nat.succ_le_succ (bitcap low))
  grind

theorem fourth (j : Nat) : ((n j)^2)^7 = (128^j)^4 := by
  unfold n
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
    show j*(2*7) = 14*j by grind, Nat.pow_mul, Nat.mul_comm j 4, Nat.pow_mul]

theorem small_error (low : limit j ≤ x) (high : x < limit (j+1))
    (bill : w*(n j)^2 ≤ C*x) :
    w^7 ≤ C^7*x^3*(768*(x.log2+1))^4 := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos (by decide) : 0 < 128^j) : 0 < (128^j)^4)
  rw [← fourth, ← Nat.mul_pow]
  calc
    _ ≤ (C*x)^7 := Nat.pow_le_pow_left bill _
    _ = C^7*x^3*x^4 := by rw [Nat.mul_pow, show x^7 = x^3*x^4 from Nat.pow_add x 3 4]; ac_rfl
    _ ≤ C^7*x^3*(768*(x.log2+1)*128^j)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (next low high) _)
    _ = _ := by rw [Nat.mul_pow _ (128^j),fourth]; ac_rfl

theorem large_error (high : q < p*n (j+1)) (bill : w*(n j)^2 ≤ C*x) :
    w*q^2 ≤ 16*C*x*p^2 := by
  have eq : n (j+1) = n j * 4 := Nat.pow_succ ..
  rw [eq] at high
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt high) 2))
  rw [Nat.mul_pow, Nat.mul_pow]
  have := Nat.mul_le_mul_right (p^2*16) bill
  grind

theorem slack (hj : 0 < j) (low : limit j ≤ x) :
    0 < phi j ∧ (n j)^2 ≤ x ∧ 3 * n j * phi j ≤ x := by
  have ph : 0 < phi j := Nat.mul_pos (Nat.mul_pos (positive _) (Nat.pow_pos (by decide))) (by omega)
  have sn := Nat.pow_le_pow_right (positive j) (by decide : 1 ≤ 2)
  rw [Nat.pow_one] at sn
  unfold limit at low
  exact ⟨ph,Nat.le_trans (Nat.le_mul_of_pos_right _ ph) (by grind),
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 sn)) low⟩

theorem width (hj : 0 < j) (fit : fits x p q j) : p*x*n j + q*n j ≤ 2*x*q := by
  have h := Nat.le_trans (Nat.le_mul_of_pos_left _ (positive j))
    (show n j * n j ≤ x by rw [← Nat.pow_two]; exact (slack hj fit.1).2.1)
  have := Nat.mul_le_mul_right x fit.2
  have := Nat.mul_le_mul_right q h
  grind


def constant (D j₀ C M : Nat) := D*(n j₀)^2 + C*(M*M+2)

/-- A finite version of the last optimization. Can w means a program
for the requested dimensions exists with log overhead at most w.
The wide premise is used only on the dyadic subsequence where the
available width of 2x/n extra bits covers the request plus rounding. -/
theorem optimize {j₀ D : Nat} (Can : Nat → Prop)
    (range : p ≤ q) (start : 0 < j₀)
    (direct : Can (D*x))
    (wide : ∀ j ≥ j₀, 3*n j*phi j ≤ x → p*x*n j + q*n j ≤ 2*x*q →
      ∃ w, Can w ∧ w ≤ C*(phi j + cutoff (M*M*x) ((n j)^2))) :
    let c := constant D j₀ C M
    ∃ w, Can w ∧ (w^7 ≤ c^7*x^3*(768*(x.log2+1))^4 ∨ w*q^2 ≤ 16*c*x*p^2) := by
  obtain ⟨j,h,top⟩ := choose (x := x) range
  let c := constant D j₀ C M
  have bill : ∃ w, Can w ∧ w*(n j)^2 ≤ c*x := by
    by_cases hj : j₀ ≤ j
    · have pos := Nat.lt_of_lt_of_le start hj
      obtain ⟨_,nx,room⟩ := slack pos h.1
      obtain ⟨w,hw,price⟩ := wide j hj room (width pos h)
      refine ⟨w,hw,?_⟩
      have h1 := Nat.mul_le_mul_right ((n j)^2) price
      have h2 := WideList.ceil_upper (p := M*M*x) (Nat.pow_pos (positive j) (n := 2))
      have h3 := h.1
      unfold limit at h3
      have h4 : (phi j+cutoff (M*M*x) ((n j)^2))*(n j)^2 ≤ (M*M+2)*x := by
        rw [Nat.add_mul,Nat.add_mul]
        grind
      have := Nat.mul_le_mul_left C h4
      unfold c constant
      grind
    · have h1 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 4)
        (Nat.le_of_not_ge hj)) 2
      have h2 := Nat.mul_le_mul_left (D*x) h1
      refine ⟨_,direct,?_⟩
      unfold c constant n
      grind
  obtain ⟨w,hw,hwc⟩ := bill
  refine ⟨w,hw,?_⟩
  by_cases high : limit (j+1) ≤ x
  · exact .inr (large_error (Nat.lt_of_not_ge (fun h' => top ⟨high,h'⟩)) hwc)
  · exact .inl (small_error h.1 (Nat.lt_of_not_ge high) hwc)

/-- At Δ=0 and positive x the second case cannot occur at the chosen
scale. The same optimization gives the pure 4/7 error bound. -/
theorem at_boundary {j₀ D : Nat} (Can : Nat → Prop)
    (start : 0 < j₀) (direct : Can (D*x))
    (wide : ∀ j ≥ j₀, 3*n j*phi j ≤ x → n j ≤ 2*x →
      ∃ w, Can w ∧ w ≤ C*(phi j + cutoff (M*M*x) ((n j)^2))) :
    ∃ w, Can w ∧ w^7 ≤ (constant D j₀ C M)^7*x^3*(768*(x.log2+1))^4 := by
  obtain ⟨w,h,hb⟩ := optimize (p := 0) (q := 1) (C := C) (M := M)
    Can (by decide) start direct (fun j hj h b => wide j hj h (by simpa using b))
  refine ⟨w,h,?_⟩
  cases hb with
  | inl a => exact a
  | inr a =>
    simp at a
    simp [a]

end ThinMatmul.Boundary
