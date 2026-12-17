import ThinMatmul.DyadicField

/-!
The remaining two mesh estimates. Use one proof for squares and
cubes. Each band with m visits contributes at most 1/m or 1/m².
Sum the uncapped bands by telescoping 2−2/m.
-/
namespace ThinMatmul.Dyadic
open Lean.Grind OrderedRing Gains
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {x y : K} {m n : Nat}

def weight (cube : Bool) (x : K) := if cube then x*x else x
def moment (K : Type v) [Field K] (cube : Bool) (l : List Pair) :=
  (l.map (fun p => frac K p * weight cube (frac K p))).sum
def cap (K : Type v) [Field K] (cube : Bool) (m : Nat) := weight cube (1/(m:K))

theorem reciprocal (hm : 0 < m) : 0 < 1/(m:K) ∧ 1/(m:K) ≤ 1 := by
  have hp := cast_pos (K:=K) hm
  have h := cast_le (K:=K) (show 1 ≤ m by omega)
  rw [Semiring.natCast_one] at h
  exact ⟨div_pos (by grind) hp,div_le hp (by grind)⟩

theorem cap_bound (cube : Bool) (hm : 0 < m) :
    0 ≤ cap K cube m ∧ cap K cube m ≤ 1/(m:K) := by
  obtain ⟨hx,hx'⟩ := reciprocal (K:=K) hm
  have hx₀ : 0 ≤ 1/(m:K) := by grind
  have hi := mul_le_mul_of_nonneg_left hx' hx₀
  have lo := mul_nonneg hx₀ hx₀
  unfold cap weight
  split <;> grind

theorem weight_mono (cube : Bool) (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ weight cube x ∧ weight cube x ≤ weight cube y := by
  have lo := mul_nonneg hx hx
  have hi := product_le hy hy hx (show 0 ≤ y by grind)
  unfold weight
  split <;> grind

theorem moment_upper (cube : Bool) (l : List Pair) (hm : 0 < m)
    (h : ∀ p ∈ l, m ≤ p.u) :
    moment K cube l ≤ (l.length:K)*(1/(m:K)*cap K cube m) := by
  induction l with
  | nil => simp only [moment,List.map_nil,List.sum_nil,List.length_nil,Semiring.natCast_zero]; grind
  | cons p l ih =>
    have e := h p (by simp)
    have hu := cast_pos (K:=K) (Nat.lt_of_lt_of_le hm e)
    have hm' := cast_pos (K:=K) hm
    have hle := cast_le (K:=K) e
    have hx : 0 ≤ frac K p := by
      have := div_pos (show (0:K) < 1 by grind) hu
      unfold frac
      grind
    have hy : frac K p ≤ 1/(m:K) := by
      have := (reciprocal (K:=K) hm).1
      have hw := mul_le_mul_of_nonneg_left hle (show 0 ≤ 1/(m:K) by grind)
      rw [Field.div_mul_cancel (by grind)] at hw
      exact div_le hu hw
    obtain ⟨hw,hb⟩ := weight_mono cube hx hy
    have local_bound := product_le hy hb hw (show 0 ≤ 1/(m:K) by grind)
    have tail := ih (fun p hp => h p (by simp [hp]))
    have a := OrderedAdd.add_le_add local_bound tail
    rw [List.length_cons, Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul,
      Semiring.add_comm ((l.length:K)*_)]
    exact a

theorem band_bound (cube : Bool) (hm : 0 < m) (h : Nat) :
    moment K cube (band m h m) ≤ cap K cube m := by
  have hp := cast_pos (K:=K) hm
  have e := moment_upper (K:=K) cube (band m h m) hm
    (fun p h => Nat.le_of_lt (band_range h).1)
  rw [band_length, ← Semiring.mul_assoc,
    show (m:K)*(1/(m:K)) = 1 by grind, Semiring.one_mul] at e
  exact e

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem moment_append (cube : Bool) (l r : List Pair) :
    moment K cube (l++r) = moment K cube l + moment K cube r := by
  induction l with
  | nil => simp only [moment,List.nil_append,List.map_nil,List.sum_nil]; grind
  | cons p l ih =>
    simp only [moment,List.cons_append,List.map_cons,List.sum_cons] at *
    rw [ih]
    grind

theorem schedule_bound (cube : Bool) (l n : Nat) :
    moment K cube (schedule l n) ≤
      2-2/(visits n l:K)+(n:K)*cap K cube (2^l) := by
  induction n with
  | zero =>
    simp only [schedule,moment,List.map_nil,List.sum_nil,visits,Nat.zero_min,Nat.pow_zero,
      Semiring.natCast_one,Semiring.natCast_zero]
    grind
  | succ n ih =>
    rw [schedule,moment_append,Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul]
    have h := band_bound (K:=K) cube (visits_pos n l) (stride n l)
    have hcap := cap_bound (K:=K) cube (visits_pos n l)
    by_cases small : n < l
    · have hg : visits (n+1) l = 2*visits n l := by
        rw [visits,visits,Nat.min_eq_left small,Nat.min_eq_left (Nat.le_of_lt small),
          Nat.pow_succ,Nat.mul_comm]
      have pos := cast_pos (K:=K) (visits_pos n l)
      have eq : 2/(visits (n+1) l:K) = 1/(visits n l:K) := by
        rw [hg,Semiring.natCast_mul,show ((2:Nat):K) = 2 by grind]
        have := mul_pos (show (0:K)<2 by grind) pos
        grind
      have e : 2/(visits n l:K) = 2*(1/(visits n l:K)) := by grind
      have := (cap_bound (K:=K) cube (Nat.pow_pos (n:=l) (by decide : 0 < 2))).1
      rw [eq]
      rw [e] at ih
      grind
    · have e : visits n l = 2^l := by rw [visits,Nat.min_eq_right (by omega)]
      have e' : visits (n+1) l = 2^l := by rw [visits,Nat.min_eq_right (by omega)]
      rw [e] at ih h
      rw [e,e']
      grind

theorem squares (l n : Nat) (hn : n ≤ (2^l)^2) :
    moment K false (schedule l n) ≤ 2+((2^l:Nat):K) := by
  have hu := cast_pos (K:=K) (visits_pos n l)
  have ht := div_pos (show (0:K)<2 by grind) hu
  have hr := cast_pos (K:=K) (show 0 < (2:Nat)^l from Nat.pow_pos (by decide))
  have he := cast_le (K:=K) hn
  rw [Semiring.natCast_pow _ 2] at he
  have hcap := cap_bound (K:=K) false (show 0 < (2:Nat)^l from Nat.pow_pos (by decide))
  have h := mul_le_mul_of_nonneg_right he hcap.1
  have e : ((2^l:Nat):K)^2 * cap K false (2^l) = ((2^l:Nat):K) := by
    change ((2^l:Nat):K)^2 * (1/((2^l:Nat):K)) = ((2^l:Nat):K)
    grind
  rw [e] at h
  have := schedule_bound (K:=K) false l n
  grind

theorem cubes_bound (l n : Nat) (hn : n ≤ (2^l)^2) :
    moment K true (schedule l n) ≤ 3 := by
  have hu := cast_pos (K:=K) (visits_pos n l)
  have ht := div_pos (show (0:K)<2 by grind) hu
  have hr := cast_pos (K:=K) (show 0 < (2:Nat)^l from Nat.pow_pos (by decide))
  have he := cast_le (K:=K) hn
  rw [Semiring.natCast_pow _ 2] at he
  have hcap := cap_bound (K:=K) true (show 0 < (2:Nat)^l from Nat.pow_pos (by decide))
  have h := mul_le_mul_of_nonneg_right he hcap.1
  have e : ((2^l:Nat):K)^2 * cap K true (2^l) = 1 := by
    change ((2^l:Nat):K)^2 * (1/((2^l:Nat):K) * (1/((2^l:Nat):K))) = 1
    grind
  rw [e] at h
  have := schedule_bound (K:=K) true l n
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem cubes_eq (l : List Pair) : cubes (times K l) = moment K true l := by
  unfold cubes times moment
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  change frac K p ^ 3 = frac K p * (frac K p * frac K p)
  grind

/-- All four mesh estimates of Appendix B, with the actual dyadic
schedule and the same t-list that the balancing lemma consumes. -/
theorem totals (L : Log K) (hn : 2 ≤ n) :
    let s := schedule (level n) n
    let r := 2^level n
    Path s 1 (2^n) ∧ Mesh (times K s) ∧ s.length ≤ n*r ∧
    duration L (times K s) = (n:K)*L.ln 2 ∧
    moment K false s ≤ 2+(r:K) ∧ cubes (times K s) ≤ 3 := by
  have h := (level_bounds hn).1
  refine ⟨path _ _,mesh _ _,steps _ _,exact_duration L _ _,squares _ _ h,?_⟩
  rw [cubes_eq]
  exact cubes_bound _ _ h

end ThinMatmul.Dyadic
