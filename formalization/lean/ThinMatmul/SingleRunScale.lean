import ThinMatmul.SingleRunLoans
import ThinMatmul.PopulationParameters

/-! The exact loan inequalities hold eventually for every fixed gain and cost constant. -/
namespace ThinMatmul.SingleRun
open Population
variable {m n d T A D K : Nat}

private theorem double_step (hm : 64 ≤ m) : (m+1)^18 ≤ 2*m^18 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 64^18 from Nat.pow_pos (by decide))
  calc
    _ = (64*(m+1))^18 := (Nat.mul_pow _ _ _).symm
    _ ≤ (65*m)^18 := Nat.pow_le_pow_left (by omega) _
    _ = 65^18 * m^18 := Nat.mul_pow _ _ _
    _ ≤ (2*64^18)*m^18 := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by ac_rfl

private theorem growth (hT : 64 ≤ T) (seed : A*T^18 ≤ 2^(T-1)) (hm : T ≤ m) :
    A*m^18 ≤ 2^(m-1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : T = m+1
    · subst T; exact seed
    have ih := ih (by omega)
    calc
      _ ≤ A*(2*m^18) := Nat.mul_le_mul_left _ (double_step (by omega))
      _ = A*m^18*2 := by ac_rfl
      _ ≤ 2^(m-1)*2 := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← Nat.pow_succ, show (m-1).succ = m+1-1 by omega]

private theorem seed_power (hm : 10 ≤ m) : 19*m+1 ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases e : m = 9
    · subst m; decide
    have ih := ih (by omega)
    rw [Nat.pow_succ]
    omega

theorem eventual_polylog (A : Nat) : ∃ N : Nat, ∀ n, N ≤ n → A*(ell n)^18 ≤ n := by
  let T := 2^(A+10)
  have lo : 19*(A+10)+1 ≤ T := seed_power (by omega)
  have seed : A*T^18 ≤ 2^(T-1) := by
    calc
      _ ≤ 2^A*T^18 := Nat.mul_le_mul_right _ (Nat.le_of_lt Nat.lt_two_pow_self)
      _ = 2^(A+(A+10)*18) := by unfold T; rw [← Nat.pow_mul,Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨2^T,fun n hn => ?_⟩
  have ht : T ≤ ell n :=
    Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide) lt)
      (Nat.le_trans hn (ell_lower n)))
  have pos : 1 < n := Nat.lt_of_lt_of_le (Nat.one_lt_two_pow (by omega)) hn
  apply Nat.le_trans (growth (by omega) seed ht)
  unfold ell
  rw [Nat.add_sub_cancel]
  exact Nat.le_trans (Nat.log2_self_le (by omega)) (by omega)

def loan (K n : Nat) := K*(r n*(ell n)^3)

theorem small_loan (hn : 257 ≤ n) (tiny : ((4*D*K)^6*64)*(ell n)^18 ≤ n) :
    (4*(D*loan K n))^3 ≤ n^2 := by
  suffices h : ((4*(D*loan K n))^3)^2 ≤ (n^2)^2 from
    Nat.le_of_not_gt (fun lt => Nat.not_le_of_gt (Nat.pow_lt_pow_left lt (by decide)) h)
  calc
    _ = ((4*D*K)^6 * (ell n)^18)*(r n*r n)^3 := by
      have eq : 4*(D*loan K n) = (4*D*K*(ell n)^3)*r n := by unfold loan; ac_rfl
      rw [eq,← Nat.pow_mul,show 3*2 = 6 by decide,← Nat.pow_two,← Nat.pow_mul,
        show 2*3 = 6 by decide,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul]

    _ ≤ ((4*D*K)^6 * (ell n)^18)*(4*n)^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mesh_size hn).2.2 _)
    _ = (((4*D*K)^6*64)*(ell n)^18)*n^3 := by
      rw [Nat.mul_pow 4 n 3,show 4^3 = 64 by decide]
      rw [← Nat.mul_assoc, Nat.mul_assoc ((4*D*K)^6), Nat.mul_comm ((ell n)^18) 64, ← Nat.mul_assoc]
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ tiny
    _ = _ := by rw [Nat.mul_comm,← Nat.pow_succ,← Nat.pow_mul]

theorem eventual_loan (D K : Nat) : ∃ N : Nat, ∀ n, N ≤ n → (4*(D*loan K n))^3 ≤ n^2 := by
  obtain ⟨N,h⟩ := eventual_polylog ((4*D*K)^6*64)
  exact ⟨max N 257,fun n hn => small_loan (by omega) (h n (by omega))⟩

/-- The gain on each pair finances the next run including the prefix reserve.
The gain inputs are lower bounds on the completed runs, in bits. -/
theorem eventually_paid (D K E : Nat) (hD : 0 < D) :
    ∃ N, ∀ n d x y z : Nat, N ≤ n → n*r n*ell n ≤ d →
    (3*E+1)*d ≤ x →
    D*x + n*first n d ≤ D*(y+E*d) →
    D*y + n*second n d ≤ D*(z+E*d) →
    loan K n*first n d + E*d ≤ x ∧ loan K n*second n d + E*d ≤ y ∧
    loan K n*last n d + E*d ≤ z := by
  obtain ⟨N,ok⟩ := eventual_loan D K
  refine ⟨max N 257,fun n d x y z hn hd => ?_⟩
  have h := (mesh_size (n := n) (by omega)).1
  have bound : n ≤ d := Nat.le_trans (Nat.le_mul_of_pos_right _ h)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ (ell_pos _)) hd)
  exact coverage (by omega) bound hD (ok n (by omega))

end ThinMatmul.SingleRun
