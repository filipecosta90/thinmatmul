import ThinMatmul.PopulationInformation

/-!
The distribution and type-class loss actually used in each batch of
the four-label construction. The parameter early distinguishes the first and second
moves. The four masses are x,y,y,z.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s n : Nat} {p : Pair} {e : Bool} {w : Labels s}

def mult (p : Pair) (early : Bool) := if early then 2*p.u-1 else 2*p.u-2
def counts (p : Pair) (early : Bool) (s : Nat) :=
  if early then first p.u s else second p.u s

def px (K : Type v) [Field K] (p : Pair) (e : Bool) :=
  ((mult p e:K)-1)*(1-frac K p)/(mult p e:K)
def py (K : Type v) [Field K] (p : Pair) (e : Bool) :=
  (1-frac K p)/(mult p e:K)
def pz (K : Type v) [Field K] (p : Pair) (e : Bool) :=
  if e then 1/(mult p e:K) else py K p e

def info (L : Log K) (p : Pair) (e : Bool) (s : Nat) :=
  information L s (counts p e s) (px K p e) (py K p e) (pz K p e)

theorem mult_range (ok : p.Valid) (e : Bool) :
    2 ≤ mult p e ∧ p.u ≤ mult p e ∧ mult p e ≤ 2*p.u := by
  have h := ok.1
  unfold mult
  split <;> omega

theorem mult_cast (ok : p.Valid) (e : Bool) :
    2 ≤ (mult p e:K) ∧ (p.u:K) ≤ mult p e ∧ (mult p e:K) ≤ 2*p.u := by
  obtain ⟨h₁,h₂,h₃⟩ := mult_range ok e
  have a := cast_le (K:=K) h₁
  have b := cast_le (K:=K) h₃
  rw [Semiring.natCast_mul,show ((2:Nat):K) = 2 by grind] at b
  rw [show ((2:Nat):K) = 2 by grind] at a
  exact ⟨a,cast_le h₂,b⟩

theorem large_px (ok : p.Valid) (e : Bool) : 1 ≤ 4*px K p e := by
  have hm := (mult_cast (K:=K) ok e).1
  have ht := (frac_spec (K:=K) ok).2.1
  have lo := mul_le_mul_of_nonneg_left (show 1 ≤ 2*(1-frac K p) by grind)
    (show 0 ≤ (mult p e:K)-1 by grind)
  apply cancel_le (show 0 < (mult p e:K) by grind)
  rw [px,Semiring.mul_assoc,Field.div_mul_cancel (by grind)]
  rw [show ((mult p e:K)-1)*(2*(1-frac K p)) = 2*(((mult p e:K)-1)*(1-frac K p)) by grind] at lo
  grind

theorem law_first (ok : p.Valid) :
    let t := frac K p
    px K p true = ordinary (p₁ t) (A₀ t) (p₁ t-1) ∧
    py K p true = ordinary (p₁ t) (A₀ t) 1 ∧ pz K p true = A₀ t := by
  obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) ok
  obtain ⟨he,_,h⟩ := fractions h₁ h₂
  dsimp only
  rw [(h _).1,(h _).1,Semiring.one_mul,he,(parent_values ok).1]
  exact ⟨rfl,rfl,rfl⟩

theorem law_second (ok : p.Valid) :
    let t := frac K p
    px K p false = ordinary (p₂ t) (B₀ t) (p₂ t-1) ∧
    py K p false = ordinary (p₂ t) (B₀ t) 1 ∧ pz K p false = B₀ t := by
  obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) ok
  obtain ⟨_,he,h⟩ := fractions h₁ h₂
  dsimp only
  rw [(h _).2,(h _).2,Semiring.one_mul,he,(parent_values ok).2]
  exact ⟨rfl,rfl,rfl⟩

theorem count_fits (ok : p.Valid) (e : Bool) (s : Nat) : (counts p e s).Fits s := by
  cases e
  · exact second_fits ok.1 _
  · exact first_fits ok.1 _

theorem count_law (ok : p.Valid) (e : Bool) (s : Nat) :
    Rounded s (counts p e s) (px K p e) (py K p e) (pz K p e) := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  obtain ⟨h₁,h₂⟩ := parents ht ht'
  obtain ⟨a,a',b,b'⟩ := probabilities ht ht'
  have big := large_px (K:=K) ok e
  cases e
  · obtain ⟨x,y,z⟩ := law_second (K:=K) ok
    rw [x,y,z]
    refine ⟨count_fits ok _ _,x ▸ big,ordinary_pos h₂ b' (by grind), b,?_,
      middle_second ok s,exchange_second ok s⟩
    rw [ordinary_sum h₂]
    grind
  · obtain ⟨x,y,z⟩ := law_first (K:=K) ok
    rw [x,y,z]
    refine ⟨count_fits ok _ _,x ▸ big,ordinary_pos h₁ a' (by grind), a,?_,
      middle_first ok s,exchange_first ok s⟩
    rw [ordinary_sum h₁]
    grind

theorem digit_bracket (hn : 0 < n) (w : Labels s) :
    (2^n)^(digits w n) ≤ (typeWords w).length ∧
    (typeWords w).length < (2^n)^(digits w n+1) := by
  refine ⟨digit_room w n,?_⟩
  rw [← Nat.pow_mul]
  refine Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) ?_)
  have h := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (digits w n))
  rw [Nat.mul_comm n]
  exact h

theorem log_digits (L : Log K) (hn : 0 < n) (w : Labels s) :
    let x := (digits w n:K)*((n:K)*L.ln 2)
    x ≤ L.ln ((typeWords w).length:K) ∧ L.ln ((typeWords w).length:K) ≤ x+n*L.ln 2 := by
  obtain ⟨lo,hi⟩ := digit_bracket hn w
  have hp : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  have hc := cast_pos (K:=K) hp
  have hm := Nat.lt_of_lt_of_le (Nat.pow_pos hp) lo
  have h₁ := log_mono L (cast_pos (Nat.pow_pos hp)) (cast_le (K:=K) lo)
  have h₂ := log_mono L (cast_pos hm) (cast_le (K:=K) (Nat.le_of_lt hi))
  have e : L.ln ((2^n:Nat):K) = (n:K)*L.ln 2 := by
    rw [Semiring.natCast_pow,show ((2:Nat):K) = 2 by grind,log_pow L (by grind)]
  rw [Semiring.natCast_pow,log_pow L hc,e] at h₁
  rw [Semiring.natCast_pow,log_pow L hc,e,Semiring.natCast_succ,Semiring.right_distrib,
    Semiring.one_mul] at h₂
  exact ⟨h₁,h₂⟩

def omitted (L : Log K) (n s : Nat) := 19+4*L.ln ((s:K)+1)+n*L.ln 2

/-- Explicit information loss for the prototype and digit count. -/
theorem information_loss (L : Log K) (hn : 0 < n) (ok : p.Valid)
    (hw : Represents w (counts p e s)) :
    let retained := (digits w n:K)*((n:K)*L.ln 2)+info L p e s
    (-omitted L n s) ≤ retained ∧ retained ≤ 0 := by
  have u := type_upper L (count_law ok e s) hw
  have lo := type_lower L (count_law ok e s) hw
  have h := log_digits L hn w
  unfold omitted info
  grind

end ThinMatmul.Population
