import TiltBinomial

/-! The exact log cost of one tilted batch at the ordinary reference
probability. This includes empty batches and the floor in the clock. -/

set_option autoImplicit false

namespace ThinMatmul.ZeroTilt
open PackedHistory (Batch)
open SingleRun (Trace)
open ThinMatmul.Dyadic (Pair frac)
open RealScores (logarithm)
open Real (log)
open Population (ell)
open TiltGains (fraction tilt)
noncomputable section
variable {n M s : ℕ} {q : Pair}

def exchange (n M : ℕ) (q : Pair) (i : Bool) :=
  if i then Gains.B (frac ℝ q) (fraction n M) else Gains.A (frac ℝ q) (fraction n M)

def cost (n M : ℕ) (q : Pair) (i : Bool) :=
  if i then SharpGains.second (tilt n M) (frac ℝ q)
    else SharpGains.first (tilt n M) (frac ℝ q)

theorem cost_nonneg (hn : 257 ≤ n) (hm : M^2 ≤ n) (hq : q.Valid) (i : Bool) :
    0 ≤ cost n M q i := by
  obtain ⟨ht,hu,_⟩ := Dyadic.frac_spec (K:=ℝ) hq
  obtain ⟨hh,he⟩ := TiltGains.narrow hn hm
  obtain ⟨a,b⟩ := SharpGains.two_moves ht hu hh he
  cases i
  · exact a.1
  · exact b.1

theorem exchange_eq (hn : 257 ≤ n) (hm : M^2 ≤ n) (hq : q.Valid) (i : Bool) :
    let x := exchange n M q i
    let y := 1/(denominator q i:ℝ)
    0 < x ∧ x ≤ 1/2 ∧ 0 < y ∧ y ≤ 1/2 ∧ y ≤ 4*x ∧
      cost n M q i = SharpGains.kl x y := by
  obtain ⟨ht,hu,_⟩ := Dyadic.frac_spec (K:=ℝ) hq
  obtain ⟨hf,hf'⟩ := TiltGains.fraction_bounds hn hm
  have hle : fraction n M < 1 := by linarith
  obtain ⟨ax,ax',bx,bx'⟩ := Gains.tilted ht hu hf hle
  obtain ⟨ay,_,by',_⟩ := Gains.probabilities ht hu
  obtain ⟨ad,bd⟩ := Gains.base_le ht hu
  have qu := hq.1
  have qu' : 0 < q.u := by omega
  have t1 : frac ℝ q ≤ 1/2 := by linarith
  dsimp only
  cases i
  · have e : 1/(denominator q false:ℝ) = Gains.A₀ (frac ℝ q) := by
      rw [denominator,ite_eq_right (by decide),Nat.cast_sub (by omega : 1 ≤ 2*q.u),
        Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Gains.A₀,frac]
      field_simp
    rw [e]
    have lower : (1-fraction n M)*frac ℝ q ≤ Gains.A (frac ℝ q) (fraction n M) :=
      le_div_iff₀ (show 0 < 1-fraction n M*frac ℝ q by nlinarith) |>.mpr
        (mul_le_of_le_one_right (by exact mul_nonneg (by linarith) ht.le)
          (sub_le_self _ (by positivity)))
    have upper : Gains.A (frac ℝ q) (fraction n M) ≤ frac ℝ q := by
      rw [Gains.A,div_le_iff₀ (show 0 < 1-fraction n M*frac ℝ q by nlinarith)]
      exact (mul_le_mul_of_nonneg_right (show 1-fraction n M ≤ 1-fraction n M*frac ℝ q by nlinarith)
        ht.le).trans_eq (mul_comm _ _)
    refine ⟨ax,upper.trans t1,ay,ad.trans t1,?_,SharpGains.first_eq _ ht hu⟩
    change Gains.A₀ _ ≤ 4*Gains.A (frac ℝ q) (fraction n M)
    nlinarith
  · have e : 1/(denominator q true:ℝ) = Gains.B₀ (frac ℝ q) := by
      simp [denominator,Gains.B₀,frac,div_eq_mul_inv,mul_comm]
    rw [e]
    have g := (TiltGains.narrow hn hm).1
    have low : 1/2 ≤ fraction n M := by unfold fraction; linarith
    refine ⟨bx,?_,by',bd.trans t1,?_,SharpGains.second_eq _ ht hu⟩
    · change fraction n M * frac ℝ q ≤ 1/2
      nlinarith
    · change Gains.B₀ _ ≤ 4 * (fraction n M * frac ℝ q)
      nlinarith

theorem floor_exchange (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (hq : q.Valid)
    (i : Bool) (b : Batch) (hb : b ∈ T.plan q i) :
    (b.k:ℝ) ≤ b.s * exchange n M q i ∧ b.s * exchange n M q i < b.k + 1 := by
  have e : b.k = ((TiltGains.cfg n M (fun _ => false)).rule q i).number b.s := by
    rw [RunClock.Config.rounded _ _ (by exact show 4 ≤ n by omega) hm hq]
    exact T.data.rounded q hq i b hb
  rw [e]
  exact TiltGains.rounded_exact hn hm hq _ _

theorem tilt_batch (T : Trace s n M) (hn : 257 ≤ n) (hm : M^2 ≤ n) (hq : q.Valid)
    (i : Bool) (b : Batch) (hb : b ∈ T.plan q i) :
    let L := (retained b i:ℝ)*Gains.step logarithm (frac ℝ q)
    let g := factor b (spend q i)
    0 ≤ L - log g ∧ L - log g ≤ (b.s:ℝ)*cost n M q i + log ((b.s:ℝ)+1) + 4*log 2 := by
  obtain ⟨hx,hx',hy,hy',r,e⟩ := exchange_eq hn hm hq i
  obtain ⟨lo,hi⟩ := floor_exchange T hn hm hq i b hb
  have h := TiltBinomial.likelihood b.fit hx hx' hy hy' r lo hi
  have u := hq.1
  have eq : mass b (denominator q i) =
      TiltBinomial.weight b.s (1/(denominator q i:ℝ)) b.k := by
    rw [probability _ (show 2 ≤ denominator q i by cases i <;> simp [denominator] <;> omega),
      Batch.M, bin_eq,TiltBinomial.weight]
    ring
  have pos := TiltBinomial.positive b.fit hy (show 1/(denominator q i:ℝ) < 1 by linarith)
  have uq : 1 < (q.u:ℝ) := by exact_mod_cast u
  have sp : 0 < shrink q := div_pos (by linarith) (sub_pos.mpr uq)
  dsimp only
  rw [cancellation hq,eq,Real.log_mul pos.ne' (pow_pos sp _).ne',Real.log_pow,
    length_change hq,e]
  constructor <;> linarith [h.1,h.2]

end
end ThinMatmul.ZeroTilt
