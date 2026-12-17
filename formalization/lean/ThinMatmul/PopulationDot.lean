import ThinMatmul.PopulationLaw
import ThinMatmul.BatchCanonical

/-!
The exact returned reader dot, including both whole-group flooring
and the chosen number of digits. The multiplicity parameter of
BatchCanonical.nextDot is one below the parent size.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate BatchCanonical
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s n k V : Nat} {p : Pair} {e : Bool} {w : Labels s}

def gainBase (L : Log K) (p : Pair) (e : Bool) (s : Nat) :=
  (((counts p e s).first s):K)*L.ln ((mult p e-1:Nat):K) - (s:K)*L.ln (mult p e:K)

def earned (L : Log K) (p : Pair) (e : Bool) (s : Nat) :=
  ((s:K) - if e then ((counts p e s).exchange:K) else 0)*step L (frac K p)

theorem law_logs (L : Log K) (ok : p.Valid) (e : Bool) :
    L.ln (px K p e) = L.ln ((mult p e-1:Nat):K)-step L (frac K p)-L.ln (mult p e:K) ∧
    L.ln (py K p e) = -step L (frac K p)-L.ln (mult p e:K) ∧
    L.ln (pz K p e) = (if e then 0 else -step L (frac K p))-L.ln (mult p e:K) := by
  have m := (mult_range ok e).1
  have h := (mult_cast (K:=K) ok e).1
  have m₀ : 0 < (mult p e:K) := by grind
  have m₁ : 0 < (mult p e:K)-1 := by grind
  have ht := (frac_spec (K:=K) ok).2.1
  have ht' : 0 < 1-frac K p := by grind
  rw [px,py,L.quotient _ _ (mul_pos m₁ ht') m₀,log_mul L m₁ ht',L.quotient _ _ ht' m₀,
    cast_sub (by omega),Semiring.natCast_one]
  unfold pz py Gains.step
  split
  · rw [L.reciprocal m₀]
    grind
  · rw [L.quotient _ _ ht' m₀]
    grind

theorem info_identity (L : Log K) (ok : p.Valid) (e : Bool) (s : Nat) :
    info L p e s = gainBase L p e s - earned L p e s := by
  have h := label_sum (K:=K) (count_fits ok e s)
  obtain ⟨x,y,z⟩ := law_logs L ok e
  rw [info,information,x,y,z,gainBase,earned]
  split <;> grind

theorem earned_nonneg (L : Log K) (ok : p.Valid) (e : Bool) (s : Nat) :
    0 ≤ earned L p e s := by
  have h := count_fits ok e s
  unfold Counts.Fits at h
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  apply mul_nonneg _ (step_nonneg L ht ht')
  split
  · have := cast_le (K:=K) (show (counts p e s).exchange ≤ s by omega)
    grind
  · have : (0:K) ≤ s := natCast_nonneg
    grind

theorem log_floor (L : Log K) {a b : Nat} (hb : 0 < b) (fit : b ≤ a) :
    0 < a/b ∧ L.ln (a:K)-L.ln (b:K)-L.ln 2 ≤ L.ln ((a/b:Nat):K) ∧
    L.ln ((a/b:Nat):K) ≤ L.ln (a:K)-L.ln (b:K) := by
  have hq : 0 < a/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using fit)
  have hq' := cast_pos (K:=K) hq
  have hb' := cast_pos (K:=K) hb
  have h₁ := cast_le (K:=K) (Nat.div_mul_le_self a b)
  have h₂ := cast_le (K:=K) (show a ≤ 2*(a/b)*b by
    have h := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))
    exact Nat.le_trans (Nat.le_of_lt h) (Nat.mul_le_mul_right _ (by omega)))
  rw [Semiring.natCast_mul] at h₁
  rw [Semiring.natCast_mul,Semiring.natCast_mul,show ((2:Nat):K) = 2 by grind] at h₂
  have hi := log_mono L (mul_pos hq' hb') h₁
  have lo := log_mono L (cast_pos (Nat.lt_of_lt_of_le hb fit)) h₂
  rw [log_mul L hq' hb'] at hi
  have t : (0:K) < 2 := by grind
  rw [log_mul L (mul_pos t hq') hb',log_mul L t hq'] at lo
  exact ⟨hq,by grind,by grind⟩

theorem log_nat_pow (L : Log K) {m : Nat} (hm : 0 < m) (d : Nat) :
    L.ln ((m^d:Nat):K) = (d:K)*L.ln (m:K) := by
  rw [Semiring.natCast_pow,log_pow L (cast_pos hm)]

theorem log_binary (L : Log K) (d : Nat) :
    L.ln ((2^d:Nat):K) = (d:K)*L.ln 2 := by
  rw [log_nat_pow L (by decide),show ((2:Nat):K) = 2 by grind]

/-- The number of bits k is 20ℓ in the four-label construction. -/
def outputLength (n k : Nat) (reads : Bool) := 2^(if reads then n+k else n-k)

def returnedDot (V n k : Nat) (p : Pair) (e reads : Bool) (w : Labels s) :=
  nextDot V (mult p e-1) (digits w n) (outputLength n k reads) w

def dotError (L : Log K) (n s j k : Nat) := L.ln 2 + omitted L n s + (j:K)*(k*L.ln 2)

theorem returned_log (L : Log K) (ok : p.Valid) (hw : Represents w (counts p e s))
    (fit : (mult p e)^s ≤ V) (n k : Nat) (reads : Bool) :
    0 < returnedDot V n k p e reads w ∧
    let h := L.ln (V:K) + (digits w n:K)*L.ln (outputLength n k reads:K) + gainBase L p e s
    h - L.ln 2 ≤ L.ln (returnedDot V n k p e reads w:K) ∧
    L.ln (returnedDot V n k p e reads w:K) ≤ h := by
  have m := (mult_range ok e).1
  have hv : 0 < mult p e := by omega
  have hm : 0 < mult p e-1 := by omega
  have hy : 0 < outputLength n k reads := Nat.pow_pos (by decide)
  obtain ⟨hp,lo,hi⟩ := log_floor L (Nat.pow_pos hv) fit
  rw [log_nat_pow L hv] at lo hi
  have h₁ := Nat.pow_pos (n:=digits w n) hy
  have h₂ := Nat.pow_pos (n:=(counts p e s).first s) hm
  have hq := Nat.mul_pos hp h₁
  unfold returnedDot nextDot
  rw [Nat.sub_add_cancel hv,hw.one]
  refine ⟨Nat.mul_pos hq h₂,?_⟩
  dsimp only
  rw [Semiring.natCast_mul,log_mul L (cast_pos hq) (cast_pos h₂),
    Semiring.natCast_mul,log_mul L (cast_pos hp) (cast_pos h₁),
    log_nat_pow L hy, log_nat_pow L hm,gainBase]
  grind

theorem dot_gain (L : Log K) (hn : 0 < n) (hk : k ≤ n) (ok : p.Valid)
    (hw : Represents w (counts p e s)) (fit : (mult p e)^s ≤ V) (reads : Bool) :
    0 < returnedDot V n k p e reads w ∧
    L.ln (V:K)+earned L p e s ≤
      L.ln (returnedDot V n k p e reads w:K) + dotError L n s (digits w n) k := by
  obtain ⟨pos,lo,_⟩ := returned_log L ok hw fit n k reads
  have hi := (information_loss L hn ok hw).1
  rw [info_identity L ok] at hi
  have h₂ : (0:K) ≤ L.ln 2 := by
    have h := log_nat_nonneg L (show 0 < (2:Nat) by decide)
    rwa [show ((2:Nat):K) = 2 by grind] at h
  have hd : (n:K)*L.ln 2 - k*L.ln 2 ≤ L.ln (outputLength n k reads:K) := by
    rw [outputLength,log_binary]
    have h := mul_nonneg (show (0:K) ≤ k from natCast_nonneg) h₂
    split
    · rw [Semiring.natCast_add,Semiring.right_distrib]; grind
    · rw [cast_sub hk,show ((n:K)-k)*L.ln 2 = (n:K)*L.ln 2-k*L.ln 2 by grind]; grind
  have h := mul_le_mul_of_nonneg_left hd (show (0:K) ≤ digits w n from natCast_nonneg)
  rw [mul_sub] at h
  refine ⟨pos,?_⟩
  unfold dotError
  grind

end ThinMatmul.Population
