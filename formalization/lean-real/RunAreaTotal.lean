import RunArea

/-!
# The exact first-leg size bound on three runs

The two gains incident to the first leg sum to the full change in
length at each visit, regardless of the chosen side. Combining
this identity with the integer receipts eliminates dependence on
the number of roots from the bound on lost bits.
-/
namespace ThinMatmul.RunLoans
open Real SingleRun
open Population (r ell)
open ShortListScale (Φ)
open BudgetTransfer (actualCopies traces)
open ActualGains (Balanced onTrace)
open ThinMatmul.Dyadic (Pair)
open RealScores (logarithm)
noncomputable section
variable {μ : ℕ}
variable {n d s K I : ℕ} {z : Pair → Bool} {a : Three n d 0}

open ActualGains in
theorem full_score (s n : ℕ) (z : Pair → Bool) (ps : List Pair) :
    let f := actual n s z ps
    total f.count = s ∧
      f.gain (axis 1) + f.gain (axis 2) =
      (s:ℝ)*Gains.duration logarithm (Dyadic.times ℝ ps) := by
  induction ps with
  | nil => simp [actual,ActualGains.total,Gains.duration,Dyadic.times]
  | cons p ps ih =>
    have step : actual n s z (p::ps) = visit n z p (actual n s z ps) := rfl
    have inc : Gains.duration logarithm (Dyadic.times ℝ (p::ps)) =
        ActualGains.score p + Gains.duration logarithm (Dyadic.times ℝ ps) := rfl
    rw [step,inc]
    refine ⟨(advance_total _ _).trans ih.1,?_⟩
    change (actual n s z ps).gain _ + earn _ _ _ _ _ +
      ((actual n s z ps).gain _ + earn _ _ _ _ _) = _
    rw [add_add_add_comm,ih.2]
    cases e : z p <;> simp [earn,axis,e,ih.1] <;> ring

def Exact (T : Trace s n 0) :=
  onTrace 1 T + onTrace 2 T = (s:ℝ)*((n:ℝ)*log 2)

theorem trace_total (hn : 257 ≤ n)
    (v : PackedHistory.History ((ActualGains.cfg n z).run s)) :
    Exact ((ActualGains.cfg n z).runTrace hn (by simp) s v) := by
  rw [Exact,ActualGains.trace_identity,ActualGains.trace_identity,
    (full_score _ _ _ _).2,ActualGains.pairs,Dyadic.exact_duration]
  rfl

theorem exact_traces (hn : 513 ≤ n) (d : ℕ) (z : Pair → Bool) :
    let T := traces hn d z
    Exact T.a ∧ Exact T.b ∧ Exact T.c :=
  ⟨trace_total (by omega) _,trace_total (by omega) _,trace_total (by omega) _⟩

private theorem run_append (n I : ℕ) (gs hs : Lists) :
    run n I (gs ++ hs) = run n (run n I gs) hs ∧
      (ready n I (gs ++ hs) → ready n I gs ∧ ready n (run n I gs) hs) := by
  induction gs generalizing I with
  | nil => exact ⟨rfl,fun h => ⟨trivial,h⟩⟩
  | cons g gs ih =>
    have u := ih (issued n I g)
    exact ⟨u.1,fun h => ⟨⟨h.1,(u.2 h.2).1⟩,(u.2 h.2).2⟩⟩

private theorem run_sole {T : Trace s n 0} {X Y : ℕ} (hn : 257 ≤ n)
    (roots : 0 < s) (hs : s ≤ 2*n^5) (h : Exact T)
    (fit : ready n I T.lists) (x : funded (size 29 n s) X (receipts T 1))
    (y : funded (size 29 n s) Y (receipts T 2)) :
    area I X Y + (s:ℝ)*(n*log 2) ≤
      area (run n I T.lists) (close (size 29 n s) X (receipts T 1))
        (close (size 29 n s) Y (receipts T 2)) + 3330*(Φ n:ℝ) := by
  have b := run_area T hn roots hs fit x y
  rw [add_assoc,h] at b
  rw [Φ,BlockVariance.sigma,← mul_assoc n,Nat.cast_mul,Nat.cast_mul]
  exact b

theorem exact_area (hn : 257 ≤ n) (nd : n ≤ d) (hu : d ≤ n^5)
    (exact : Exact a.a ∧ Exact a.b ∧ Exact a.c)
    (fit : ready n I a.lists) (funds : ∀ i, (plans a i).financed 29 K n d) :
    area I (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) ≤
      area (run n I a.lists) (final K a 1) (final K a 2) + 9990*(Φ n:ℝ) := by
  obtain ⟨lo,mid,_,upper,sum⟩ := partition (by omega) nd
  have sum' : (first n d:ℝ) + second n d + last n d = 2*(d:ℝ) := by exact_mod_cast sum
  obtain ⟨eq₃,cut₃⟩ := run_append n I (a.a.lists ++ a.b.lists) a.c.lists
  obtain ⟨eq₂,cut₂⟩ := run_append n I a.a.lists a.b.lists
  obtain ⟨ab,c⟩ := cut₃ fit
  rw [eq₂] at c eq₃
  obtain ⟨u,v⟩ := cut₂ ab
  have f₁ := (funds 1)
  have f₂ := (funds 2)
  have h₁ := run_sole hn lo (by omega) exact.1 u f₁.1 f₂.1
  have h₂ := run_sole hn (lo.trans_le mid) (by omega) exact.2.1 v f₁.2.1 f₂.2.1
  have h₃ := run_sole hn (by omega) (by omega) exact.2.2 c f₁.2.2 f₂.2.2
  rw [Three.lists,eq₃]
  change area _ _ _ + _ ≤ area _ (close _ _ _) (close _ _ _) + _
  simp only [Plan.two,Plan.one,plans] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃,congrArg (fun w => w*((n:ℝ)*log 2)) sum']

def initialSlots (K n d : ℕ) :=
  (Spare.reserved n d * Spare.start K n d)*2^(2*K*d)*2^(2*n*d)

def finalArea (K : ℕ) (a : Three n d μ) :=
  actualCopies K a * final K a 1 * final K a 2

private theorem spare (a : Three n d 0) (hn : 257 ≤ n)
    (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) (hk : 10504 ≤ K) :
    0 < Spare.reserved n d * Spare.start K n d ∧
      Spare.reserved n d * Spare.start K n d ≤ 2 * Spare.initial K n d := by
  obtain ⟨_,lo,up,_⟩ := Spare.three_runs a hn (by simp) hd hu hk
  have pos := Nat.two_pow_pos (d*(r n*ell n)*ell n)
  refine ⟨(Nat.two_pow_pos _).trans_le lo,Nat.le_of_mul_le_mul_left (up.trans ?_) pos⟩
  rw [← Nat.mul_assoc _ 2 (Spare.initial K n d)]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem log_spare {H A : ℕ} (p : 0 < H) (h : H ≤ 2*A) :
    log (H:ℝ) ≤ log (A:ℝ) + 1 := by
  have pos : 0 < A := by omega
  have e := log_le_log (by positivity : (0:ℝ) < H) (by exact_mod_cast h : (H:ℝ) ≤ 2*A)
  rw [log_mul (by norm_num) (by positivity)] at e
  linarith only [e,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

private theorem log_area {X Y : ℕ} (u : 0 < I) (x : 0 < X) (y : 0 < Y) :
    log ((I*X*Y:ℕ):ℝ) = area I X Y := by
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),area]

private theorem phi_one (hn : 513 ≤ n) : 1 ≤ Φ n := by
  have : 0 < BlockVariance.sigma n := by have := (BlockVariance.parameters hn).1; omega
  exact Nat.mul_pos (by omega : 0 < n) this

private theorem log_initial (hn : 513 ≤ n)
    (ok : 0 < Spare.reserved n d * Spare.start K n d)
    (le : Spare.reserved n d * Spare.start K n d ≤ 2 * Spare.initial K n d) :
    log (initialSlots K n d:ℝ) ≤
      area (Spare.initial K n d) (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) + (Φ n:ℝ) := by
  rw [initialSlots, log_area ok (Nat.two_pow_pos _) (Nat.two_pow_pos _),area,area,
    binary,binary,binary]
  have h := log_spare ok le
  push_cast at h ⊢
  linarith only [h,(by exact_mod_cast phi_one hn : (1:ℝ) ≤ Φ n)]

theorem sharp_area (hn : 513 ≤ n) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (h : let T := traces hn d z; Balanced T.a ∧ Balanced T.b ∧ Balanced T.c)
    (tiny : (4*(4*SingleRun.loan 29 n))^3 ≤ n^2) (hk : 184801 ≤ K) :
    let a := traces hn d z
    Result K a ∧ 0 < finalArea K a ∧
    log ((initialSlots K n d:ℝ)/(finalArea K a:ℝ)) ≤ 10000*(Φ n:ℝ) ∧
    initialSlots K n d ≤ 2^(20000*Φ n)*finalArea K a := by
  let a := traces hn d z
  have hn' : 257 ≤ n := by omega
  have hd' : n*r n*ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size hn').1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd')
  have k : 3*margin 800+1 ≤ K := by unfold margin; omega
  obtain ⟨fs,_⟩ := three_pairs (good_plans a hn' hd' hu h) hn' hd' tiny k
  have dots := result a hn' hd' hu h tiny hk
  have floor : 2^(21008*d*(r n*ell n)*ell n) ≤ Spare.initial K n d :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (by omega))))
  obtain ⟨fit,loss⟩ := initial_copies a hn' (by simp) hd' hu floor
  have bound := exact_area hn' nd hu (exact_traces hn d z) fit fs
  have p : 0 < actualCopies K a := by
    have hpos := (Nat.two_pow_pos _).trans_le (floor.trans loss)
    exact Nat.pos_of_mul_pos_left hpos
  have siz : 0 < finalArea K a := Nat.mul_pos (Nat.mul_pos p dots.1.xp) dots.1.yp
  obtain ⟨ok,le⟩ := spare (K:=K) a hn' hd' hu (by omega)
  have start : 0 < initialSlots K n d :=
    Nat.mul_pos (Nat.mul_pos ok (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  have bound' : area (Spare.initial K n d) (2^(K*d)) (2^(K*d)) + 2*(d:ℝ)*(n*log 2) ≤
      log (finalArea K a:ℝ) + 9990*(Φ n:ℝ) := by
    rw [finalArea,log_area p dots.1.xp dots.1.yp]
    exact bound
  have diff : log (initialSlots K n d:ℝ) - log (finalArea K a:ℝ) ≤ 10000*(Φ n:ℝ) := by
    linarith only [bound',log_initial hn ok le,Nat.cast_nonneg (α:=ℝ) (Φ n)]
  refine ⟨dots,siz,?_,?_⟩
  · rw [log_div (by positivity) (by positivity)]
    exact diff
  · suffices (initialSlots K n d:ℝ) ≤ ((2^(20000*Φ n):ℕ):ℝ)*(finalArea K a:ℝ) by
      exact_mod_cast this
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),binary]
    push_cast
    linarith only [diff,mul_le_mul_of_nonneg_right half_log (Nat.cast_nonneg (α:=ℝ) (Φ n))]

theorem actual_area (hk : 184801 ≤ K) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ hn : 513 ≤ n, ∀ d, Φ n ≤ d → d ≤ n^5 →
      ∃ z, let a := traces hn d z
           Result K a ∧ initialSlots K n d ≤ 2^(20000*Φ n)*finalArea K a := by
  obtain ⟨N,h⟩ := eventual_loan 4 29
  refine ⟨N,?_⟩
  intro n big hn d hd hu
  obtain ⟨z,good⟩ := ActualGains.three hn d
  have u := sharp_area (z:=z) hn hd hu good (h n big) hk
  exact ⟨z,u.1,u.2.2.2⟩

/-- Allow a spare shear digit at each reserved position and a common
padded transform order for every initial root. -/
def paddedSlots (K n d R : ℕ) :=
  (2^(12*ell n)+1)^(d*(r n*ell n)) * Spare.start K n d * 2^(2*K*d) * R^(2*d)

theorem padding {R : ℕ} (hn : 513 ≤ n) (hu : d ≤ n^5)
    (hr : n^20 * R ≤ (n^20+1) * 2^n) :
    paddedSlots K n d R ≤ 4 * initialSlots K n d := by
  have spare : (2^(12*ell n)+1)^(d*(r n*ell n)) ≤ 2*Spare.reserved n d := by
    have h := WindowShear.reserved_digits (by omega : 2 ≤ n) hu
      (BlockVariance.parameters hn).2.2 (Population.ell_lower n)
    have hi : 2 ≤ n^6 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) n)
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n^6)
    rw [← Nat.mul_assoc _ 2 (Spare.reserved n d)]
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  have roots : R^(2*d) ≤ 2*2^(2*n*d) := by
    have hp : 2 ≤ n^10 := (show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)
    have hc : 2*d ≤ n^10 := by
      rw [show 10 = 5+5 by decide,pow_add]
      exact Nat.mul_le_mul ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _)) hu
    have ratio : (n^20+1)^(2*d) ≤ 2*(n^20)^(2*d) := by
      have h := BlockVariance.ratio _ hp hc (show n^10*n^10 ≤ n^20 by rw [← pow_add])
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n^10)
      rw [← mul_assoc]
      exact h.trans (Nat.mul_le_mul_right _ (by omega))
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos (n:=20) (by omega : 0 < n)) (n:=2*d))
    rw [← mul_pow]
    refine (Nat.pow_le_pow_left hr _).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm ((n^20)^(2*d)),show 2*n*d = n*(2*d) by ac_rfl,← pow_mul]
    exact Nat.mul_le_mul_right _ ratio
  unfold paddedSlots initialSlots
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ spare)) roots).trans ?_
  rw [show (4:ℕ) = 2*2 by decide]
  exact le_of_eq (by ac_rfl)

theorem padded_area {R : ℕ} (hn : 513 ≤ n) (hu : d ≤ n^5)
    (hr : n^20 * R ≤ (n^20+1) * 2^n)
    (h : initialSlots K n d ≤ 2^(20000*Φ n)*finalArea K a) :
    paddedSlots K n d R ≤ 2^(20002*Φ n)*finalArea K a := by
  refine (padding hn hu hr).trans ((Nat.mul_le_mul_left _ h).trans ?_)
  rw [← mul_assoc,show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := phi_one hn; omega))

end
end ThinMatmul.RunLoans
