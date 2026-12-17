import GuardedSearch
import FiniteDebitFrozen

/-! The depth lookup charge for the guarded search has one polynomial
bound across all admissible scales. The books are fixed for each run.
The charge excludes generating the books and executing the returned circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile.Guarded
open BudgetTransfer ShortListScale
variable {n n₁ n₂ C L N a b : ℕ}

def scanPaid (l : List (List Entry)) (a b K W R : ℕ) :
    List (Meter.Run 3) → Option (Answer a b 3 K W R) × ℕ
  | [] => (none,0)
  | t::ts =>
    let r := Meter.searchPaid t a b K W R l
    match r.1 with
    | some ans => (some ans,r.2)
    | none =>
      let tail := scanPaid l a b K W R ts
      (tail.1,r.2 + tail.2)

theorem scan_eq (l : List (List Entry)) (a b K W R : ℕ) (ps : List (Meter.Run 3)) :
    (scanPaid l a b K W R ps).1 = scan l a b K W R (ps.map Meter.strip) := by
  induction ps with
  | nil => rfl
  | cons t ts ih =>
    rw [scanPaid,List.map_cons,scan,← ih,← Meter.search_eq]
    simp only
    cases (Meter.searchPaid t a b K W R l).1 <;> rfl

theorem scan_price (M : Menu n n₁ n₂ C L) (a b K W R : ℕ) (ps : List (Triple n n₁ n₂ C L)) :
    (scanPaid (trials [n,n₁,n₂] (a*b)) a b K W R (ps.map (Meter.freeze M))).2 ≤
      ps.length * ((8*(a*b)+1)^15 * Triple.ceiling n n₁ n₂ (8*(a*b))) := by
  induction ps with
  | nil => simp [scanPaid]
  | cons p ps ih =>
    have sub : ∀ x ∈ trials [n,n₁,n₂] (a*b), x ∈ Compile.trials 3 (a*b) := fun _ h => subset h
    have bill := Meter.search_bound M p a b K W R _ sub
    have lim := sum_bounded (trials [n,n₁,n₂] (a*b)) (Triple.lookup p)
      (fun x h => Triple.lookup_le p (sub x h))
    have total := bill.trans (lim.trans (Nat.mul_le_mul_right _ (trials_three n n₁ n₂ a b)))
    rw [List.map_cons,scanPaid,Meter.freeze_eq,List.length_cons,Nat.succ_mul]
    simp only
    split
    · exact total.trans (Nat.le_add_left _ _)
    · exact (Nat.add_le_add total ih).trans_eq (Nat.add_comm ..)

def paid (M : Machine) (a b K W R : ℕ) :=
  scanPaid (trials [M.n,M.mid,M.bot] (a*b)) a b K W R M.frozen

theorem paid_eq (M : Machine) (a b K W R : ℕ) :
    (paid M a b K W R).1 = execute M a b K W R := by
  rw [paid,scan_eq,Machine.frozen,List.map_map]
  have eq : Meter.strip ∘ Meter.freeze M.table = trialList M.table :=
    funext fun p => (congrArg Meter.strip (Meter.freeze_eq M.table p)).trans
      (Meter.strip_triple M.table p)
  rw [eq,Meter.stations]
  rfl

def envelope (N : ℕ) :=
  (8*N+1)*((8*N+1)*(8*N+1))*((8*N+1)^15 * Triple.ceiling (8*N) (8*N) (8*N) (8*N))

theorem polynomial : Poly envelope := by
  have s := (Poly.constant 8).mul Poly.linear
  have p := s.add (Poly.constant 1)
  have cost : Poly (fun N => Station.ceiling (8*N) (8*N)) :=
    ((((Poly.constant 10).mul s).add ((Poly.constant 2).mul ((s.power 5).add (Poly.constant 1)))).add
      (Poly.constant 2)).mul ((((s.power 5).add s).add (Poly.constant 1)).power 2)
  exact (p.mul (p.mul p)).mul ((p.power 15).mul ((cost.add cost).add cost))

def Fits (M : Machine) (N : ℕ) := M.n ≤ 8*N ∧ M.mid ≤ 8*N ∧ M.bot ≤ 8*N

theorem paid_bound (M : Machine) (a b K W R : ℕ) (fit : Fits M (a*b)) :
    (paid M a b K W R).2 ≤ envelope (a*b) := by
  have count := M.count
  rw [← Meter.stations,List.length_map] at count
  apply (scan_price M.table a b K W R _).trans
  apply Nat.mul_le_mul (count.trans _) (Nat.mul_le_mul_left _ _)
  · exact Nat.mul_le_mul (Nat.succ_le_succ fit.1)
      (Nat.mul_le_mul (Nat.succ_le_succ fit.2.1) (Nat.succ_le_succ fit.2.2))
  · have mono (i : ℕ) (h : i ≤ 8*(a*b)) :
        Station.ceiling i (8*(a*b)) ≤ Station.ceiling (8*(a*b)) (8*(a*b)) := by
      unfold Station.ceiling
      gcongr
    exact Nat.add_le_add (Nat.add_le_add (mono _ fit.1) (mono _ fit.2.1)) (mono _ fit.2.2)

theorem uniform : ∃ k : ℕ, ∀ M : Machine, ∀ a b K W R, Fits M (a*b) →
    let r := paid M a b K W R
    r.1 = execute M a b K W R ∧ r.2 ≤ (a*b+2)^k := by
  obtain ⟨k,price⟩ := polynomial
  exact ⟨k,fun M a b K W R fit =>
    ⟨paid_eq ..,(paid_bound M a b K W R fit).trans (price _)⟩⟩

theorem target_fit {ρ x : ℝ} {M : Machine} (eq : M.n = n) (mid : M.mid = s n)
    (bot : M.bot = s (s n)) (hn : 2 ≤ n) (big : 3*(n:ℝ)*Φ n ≤ x) :
    Fits M (rows ρ x * cols ρ x) := by
  have pos : 0 < n := by omega
  have ph : 1 ≤ (Φ n:ℝ) := by
    have h : 1 ≤ Φ n := Nat.mul_pos pos (Nat.mul_pos (Nat.two_pow_pos _) (Population.ell_pos _))
    exact_mod_cast h
  have nx : (n:ℝ) ≤ 2*x := by
    linarith [le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) n) ph]
  have cap : 2^n ≤ rows ρ x * cols ρ x := by
    have h := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) nx).trans (vol_le ρ x)
    rw [Real.rpow_natCast] at h
    unfold rows cols
    exact_mod_cast h
  have sm : s (s n) ≤ s n := by
    by_cases z : s n = 0
    · rw [z]; simp [s,Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    exact below (Nat.pos_of_ne_zero z)
  have le := (Nat.lt_two_pow_self (n:=n)).le.trans cap
  have e := below pos
  unfold Fits
  omega

end ThinMatmul.Cascade.Compile.Guarded
