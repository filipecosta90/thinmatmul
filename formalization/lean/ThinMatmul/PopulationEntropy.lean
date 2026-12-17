import ThinMatmul.PopulationDot
import ThinMatmul.PopulationWidth

/-!
A bound on the actual number of selected digits. The three light
labels have probabilities at most t and logarithmic cost at most
1 + ln P, where P is the parent multiplicity. The remaining label
costs at most 12t. The estimate does not charge a full digit at
every step.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s d n k V : Nat} {p : Pair} {e : Bool} {w : Labels s} {R : K}

theorem log_two (L : Log K) : 1/2 ≤ L.ln 2 ∧ L.ln 2 ≤ 1 := by
  have lo := (log_sandwich L (show (0:K)<2 by grind) (show (0:K)<1 by grind)).1
  rw [L.quotient _ _ (by grind) (by grind),L.one] at lo
  have hi := L.upper 2 (by grind)
  grind

theorem step_at_most_one (L : Log K) (ok : p.Valid) : Gains.step L (frac K p) ≤ 1 := by
  obtain ⟨ht,ht',_⟩ := frac_spec (K:=K) ok
  have h := L.upper _ (div_pos (show (0:K)<1 by grind) (show 0 < 1-frac K p by grind))
  have u := div_le (a:=2) (show 0 < 1-frac K p by grind) (show 1 ≤ 2*(1-frac K p) by grind)
  rw [L.reciprocal (by grind)] at h
  unfold Gains.step
  grind

theorem small_probs (ok : p.Valid) (e : Bool) :
    py K p e ≤ frac K p ∧ pz K p e ≤ frac K p := by
  obtain ⟨ht,_,he⟩ := frac_spec (K:=K) ok
  obtain ⟨h₁,h₂,_⟩ := mult_cast (K:=K) ok e
  have h := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ frac K p by grind)
  rw [he] at h
  have hm : 0 < (mult p e:K) := by grind
  have hy : py K p e ≤ frac K p := div_le hm (by grind)
  refine ⟨hy,?_⟩
  unfold pz
  split
  · exact div_le hm h
  · exact hy

theorem heavy_cost (L : Log K) (ok : p.Valid) (e : Bool) :
    -L.ln (px K p e) ≤ 12*frac K p := by
  have c := count_law (K:=K) ok e 0
  have hx := c.large
  have hp : 0 < px K p e := by grind
  have norm := c.normalized
  have hh := small_probs (K:=K) ok e
  have ht := (frac_spec (K:=K) ok).1
  have bound := mul_le_mul_of_nonneg_left hx (show 0 ≤ 3*frac K p by grind)
  rw [show 3*frac K p*(4*px K p e) = 12*frac K p*px K p e by grind] at bound
  have lo := (log_sandwich L hp (show (0:K) < 1 by grind)).1
  rw [L.quotient _ _ hp (by grind),L.one] at lo
  apply cancel_le hp
  rw [show -L.ln (px K p e)*px K p e = -(px K p e*(L.ln (px K p e)-0)) by grind]
  grind

theorem light_cost (L : Log K) (ok : p.Valid) (e : Bool) (h : L.ln (mult p e:K) ≤ R) :
    -L.ln (py K p e) ≤ 1+R ∧ -L.ln (pz K p e) ≤ 1+R := by
  obtain ⟨_,y,z⟩ := law_logs L ok e
  have := step_at_most_one L ok
  rw [y,z]
  split <;> grind

theorem entropy (L : Log K) (ok : p.Valid) (e : Bool) (s : Nat)
    (h : L.ln (mult p e:K) ≤ R) :
    -info L p e s ≤ (15+3*R)*(s:K)*frac K p := by
  let c := counts p e s
  have law := count_law (K:=K) ok e s
  have r := log_nat_nonneg L (show 0 < mult p e by have := (mult_range ok e).1; omega)
  have nr : 0 ≤ 1+R := by grind
  obtain ⟨hy,hz⟩ := small_probs (K:=K) ok e
  obtain ⟨y,z⟩ := light_cost L ok e h
  have ns : (0:K) ≤ s := natCast_nonneg
  have hm : (c.middle:K) ≤ (s:K)*frac K p :=
    Std.le_trans law.floorY.1 (mul_le_mul_of_nonneg_left hy ns)
  have he : (c.exchange:K) ≤ (s:K)*frac K p :=
    Std.le_trans law.floorZ.1 (mul_le_mul_of_nonneg_left hz ns)
  have hf := cast_le (K:=K) (show c.first s ≤ s from Nat.sub_le _ _)
  have ht := (frac_spec (K:=K) ok).1
  have x₁ := product_le (heavy_cost L ok e) hf (show (0:K) ≤ c.first s from natCast_nonneg) (by grind)
  have y₁ := product_le y hm (show (0:K) ≤ c.middle from natCast_nonneg) nr
  have z₁ := product_le z he (show (0:K) ≤ c.exchange from natCast_nonneg) nr
  have q := OrderedAdd.add_le_add (OrderedAdd.add_le_add (OrderedAdd.add_le_add x₁ y₁) y₁) z₁
  rw [show -info L p e s =
      -L.ln (px K p e)*c.first s + -L.ln (py K p e)*c.middle +
      -L.ln (py K p e)*c.middle + -L.ln (pz K p e)*c.exchange by
        unfold c info information; grind]
  rw [show (15+3*R)*(s:K)*frac K p =
      12*frac K p*s+(1+R)*((s:K)*frac K p)+(1+R)*((s:K)*frac K p)+(1+R)*((s:K)*frac K p)
      by grind]
  exact q

theorem digit_energy (L : Log K) (hn : 0 < n) (ok : p.Valid)
    (hw : Represents w (counts p e s)) (hs : s ≤ d) (h : L.ln (mult p e:K) ≤ R) :
    (digits w n:K)*((n:K)*L.ln 2) ≤ (15+3*R)*(d:K)*Gains.step L (frac K p) := by
  have h₁ := (information_loss L hn ok hw).2
  have h₂ := entropy L ok e s h
  have hr := log_nat_nonneg L (show 0 < mult p e by have := (mult_range ok e).1; omega)
  have ha : 0 ≤ 15+3*R := by grind
  have ht := frac_spec (K:=K) ok
  have hl := (step_bounds L ht.1 ht.2.1).1
  have h₃ := product_le (mul_le_mul_of_nonneg_left (cast_le (K:=K) hs) ha) hl (by grind)
    (mul_nonneg ha (show (0:K) ≤ d from natCast_nonneg))
  exact Std.le_trans (show _ ≤ -info L p e s by grind) (Std.le_trans h₂ h₃)

theorem omitted_mono (L : Log K) (n : Nat) (hs : s ≤ d) : omitted L n s ≤ omitted L n d := by
  have hs' := cast_le (K:=K) hs
  have hn : (0:K) ≤ s := natCast_nonneg
  have := log_mono L (show 0 < (s:K)+1 by grind) (show (s:K)+1 ≤ (d:K)+1 by grind)
  unfold omitted
  grind

def digitRate (R : K) (d n k : Nat) := (k:K)*((15+3*R)*(d:K))/(n:K)
def overhead (L : Log K) (d n k : Nat) (R t : K) :=
  L.ln 2 + omitted L n d + digitRate R d n k * Gains.step L t

theorem dot_overhead (L : Log K) (hn : 0 < n) (k : Nat) (ok : p.Valid)
    (hw : Represents w (counts p e s)) (hs : s ≤ d) (h : L.ln (mult p e:K) ≤ R) :
    dotError L n s (digits w n) k ≤ overhead L d n k R (frac K p) := by
  have m := mul_le_mul_of_nonneg_left (digit_energy L hn ok hw hs h)
    (show (0:K) ≤ k from natCast_nonneg)
  have p₀ := cast_pos (K:=K) hn
  have v : (digits w n:K)*((k:K)*L.ln 2) ≤ digitRate R d n k * Gains.step L (frac K p) := by
    apply cancel_le p₀
    rw [show (digits w n:K)*((k:K)*L.ln 2)*n = (k:K)*((digits w n:K)*(n*L.ln 2)) by grind,
      show digitRate R d n k * Gains.step L (frac K p)*n =
      (k:K)*((15+3*R)*d*Gains.step L (frac K p)) by unfold digitRate; grind]
    exact m
  have o := omitted_mono L n hs
  unfold dotError overhead
  grind

end ThinMatmul.Population
