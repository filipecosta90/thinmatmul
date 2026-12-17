import ThinMatmul.DyadicSums

/-!
The actual integer batch counts in the four-label construction. There are four labels.
The two interior ordinary labels receive identical counts. Rounding
these and the exchange count down leaves all the slack in label one.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {u s m r : Nat} {p : Pair}

/-- The common interior count and the exchange count. -/
structure Counts where
  middle : Nat
  exchange : Nat
  deriving DecidableEq, Repr

def Counts.Fits (c : Counts) (s : Nat) := 2*c.middle+c.exchange ≤ s

def Counts.first (c : Counts) (s : Nat) := s-(2*c.middle+c.exchange)

def first (u s : Nat) : Counts := ⟨s*(u-1)/(u*(2*u-1)),s/(2*u-1)⟩
def second (u s : Nat) : Counts := ⟨s/(2*u),s/(2*u)⟩

theorem first_small (hu : 2 ≤ u) (s : Nat) : (first u s).middle ≤ (first u s).exchange := by
  have h := Nat.div_le_div_right (c:=u*(2*u-1)) (Nat.mul_le_mul_left s (Nat.sub_le u 1))
  rw [Nat.mul_comm s u, Nat.mul_div_mul_left _ _ (by omega : 0 < u)] at h
  exact h

theorem first_fits (hu : 2 ≤ u) (s : Nat) : (first u s).Fits s := by
  have h : 3*(first u s).exchange ≤ s := Nat.le_trans
    (Nat.mul_le_mul_right _ (show 3 ≤ 2*u-1 by omega)) (Nat.mul_div_le s _)
  have := first_small hu s
  unfold Counts.Fits
  omega

theorem second_fits (hu : 2 ≤ u) (s : Nat) : (second u s).Fits s := by
  have h : 3*(s/(2*u)) ≤ s := Nat.le_trans
    (Nat.mul_le_mul_right _ (show 3 ≤ 2*u by omega)) (Nat.mul_div_le s _)
  simp only [Counts.Fits,second]
  omega

theorem counts_sum {c : Counts} (h : c.Fits s) :
    c.first s + c.middle + c.middle + c.exchange = s := by
  unfold Counts.Fits at h
  unfold Counts.first
  omega

def Floor (q : Nat) (x : K) := (q:K) ≤ x ∧ x < (q:K)+1

theorem floor_ratio (a : Nat) {b : Nat} (hb : 0 < b) :
    Floor (a/b) ((a:K)/b) := by
  have hp := cast_pos (K:=K) hb
  have lo := cast_le (K:=K) (Nat.div_mul_le_self a b)
  have hi := cast_lt (K:=K) ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b)))
  rw [Semiring.natCast_mul] at lo hi
  rw [Semiring.natCast_succ] at hi
  constructor
  · apply cancel_le hp
    rw [Field.div_mul_cancel (by grind)]
    exact lo
  · by_cases e : ((a/b:Nat):K)+1 ≤ (a:K)/b
    · have h := mul_le_mul_of_nonneg_right e (show 0 ≤ (b:K) by grind)
      rw [Field.div_mul_cancel (by grind)] at h
      grind
    · grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem numerals (hv : p.Valid) :
    ((2*p.u-1:Nat):K) = 2*(p.u:K)-1 ∧ ((2*p.u:Nat):K) = 2*(p.u:K) ∧
    ((p.u-1:Nat):K) = (p.u:K)-1 := by
  have h := hv.1
  rw [cast_sub (by omega),cast_sub (show 1 ≤ p.u by omega),Semiring.natCast_mul,
    Semiring.natCast_one,show ((2:Nat):K) = 2 by grind]
  exact ⟨rfl,rfl,rfl⟩

theorem parent_values (hv : p.Valid) :
    p₁ (frac K p) = ((2*p.u-1:Nat):K) ∧ p₂ (frac K p) = ((2*p.u-2:Nat):K) := by
  have h := hv.1
  have hu := u_pos (K:=K) hv
  have ht := (frac_spec (K:=K) hv).1
  rw [(numerals hv).1,cast_sub (show 2 ≤ 2*p.u by omega),(numerals hv).2.1,
    show ((2:Nat):K) = 2 by grind]
  unfold p₁ p₂ frac at *
  grind

theorem exchange_first (hv : p.Valid) (s : Nat) :
    Floor (first p.u s).exchange ((s:K)*A₀ (frac K p)) := by
  obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) hv
  have h := hv.1
  rw [(fractions h₁ h₂).1,(parent_values hv).1,show (s:K)*(1/((2*p.u-1:Nat):K)) =
      (s:K)/((2*p.u-1:Nat):K) by grind]
  exact floor_ratio s (by omega)

theorem exchange_second (hv : p.Valid) (s : Nat) :
    Floor (second p.u s).exchange ((s:K)*B₀ (frac K p)) := by
  have h := hv.1
  have hu := u_pos (K:=K) hv
  have he : (s:K)*B₀ (frac K p) = (s:K)/((2*p.u:Nat):K) := by
    rw [(numerals hv).2.1]
    have := mul_pos (show (0:K)<2 by grind) hu
    unfold B₀ frac
    grind
  rw [he]
  exact floor_ratio s (by omega)

theorem middle_first (hv : p.Valid) (s : Nat) :
    Floor (first p.u s).middle
      ((s:K)*ordinary (p₁ (frac K p)) (A₀ (frac K p)) 1) := by
  have h := hv.1
  have hu := u_pos (K:=K) hv
  have hc := cast_pos (K:=K) (show 0 < 2*p.u-1 by omega)
  have := mul_pos hu hc
  obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) hv
  rw [((fractions h₁ h₂).2.2 1).1,(parent_values hv).1]
  have e : (s:K)*(1*(1-frac K p)/((2*p.u-1:Nat):K)) =
      ((s*(p.u-1):Nat):K)/((p.u*(2*p.u-1):Nat):K) := by
    rw [Semiring.natCast_mul,Semiring.natCast_mul,(numerals hv).2.2]
    unfold frac
    grind
  rw [e]
  exact floor_ratio _ (Nat.mul_pos (by omega) (by omega))

theorem middle_second (hv : p.Valid) (s : Nat) :
    Floor (second p.u s).middle
      ((s:K)*ordinary (p₂ (frac K p)) (B₀ (frac K p)) 1) := by
  obtain ⟨h₁,h₂,_⟩ := frac_spec (K:=K) hv
  rw [((fractions h₁ h₂).2.2 1).2, Semiring.one_mul, ← (fractions h₁ h₂).2.1]
  exact exchange_second hv s

end ThinMatmul.Population
