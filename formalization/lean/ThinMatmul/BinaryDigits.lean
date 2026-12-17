import ThinMatmul.BinaryComparison
import ThinMatmul.PopulationEntropy

/-!
# The binary schedule inherits the finite error and digit bounds

The same exchange count determines both schedules. The binary
code uses no more digits. Comparing the total dot volumes *before*
taking digits allows us to charge the digit loss just once.
-/
namespace ThinMatmul.BinaryBatch
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate Population
universe u
variable {K : Type u} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s n k d V : Nat} {v w : Labels s} {p : Pair} {e : Bool} {R : K}

theorem digit_compare (hn : 0 < n) (hw : Binary w)
    (same : (List.ofFn v).count 3 = (List.ofFn w).count 3) :
    digits w n ≤ digits v n := by
  have h := Nat.lt_of_le_of_lt
    (Nat.le_trans (digit_room w n) (compare 1 hw same).1) (digit_bracket hn v).2
  exact Nat.le_of_lt_succ (Nat.lt_of_not_le fun e =>
    Nat.not_le_of_lt h (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) e))

/-- The binary prototype with the exchange count prescribed by either move. -/
theorem exists_prototype (ok : p.Valid) (e : Bool) (s : Nat) :
    ∃ w : Labels s, Binary w ∧ (List.ofFn w).count 3 = (counts p e s).exchange := by
  have h := count_fits ok e s
  unfold Counts.Fits at h
  obtain ⟨w,hw,_,he,_⟩ := prototype (show (counts p e s).exchange ≤ s by omega)
  exact ⟨w,hw,he⟩

theorem digit_energy (L : Log K) (hn : 0 < n) (ok : p.Valid)
    (hw : Binary w) (he : (List.ofFn w).count 3 = (counts p e s).exchange)
    (hs : s ≤ d) (h : L.ln (mult p e:K) ≤ R) :
    (digits w n:K)*((n:K)*L.ln 2) ≤ (15+3*R)*(d:K)*Gains.step L (frac K p) := by
  obtain ⟨v,hv⟩ := exists_labels (count_fits ok e s)
  have le := cast_le (K:=K) (digit_compare hn hw (hv.four.trans he.symm))
  have t := (log_two L).1
  exact Std.le_trans (mul_le_mul_of_nonneg_right le
    (mul_nonneg (show (0:K) ≤ n from natCast_nonneg) (by grind)))
    (Population.digit_energy L hn ok hv hs h)

def base (L : Log K) (m : Nat) (w : Labels s) :=
  ((List.ofFn w).count 0:K)*L.ln ((m+1:Nat):K) - (s:K)*L.ln (m:K)

theorem words_pos (w : Labels s) : 0 < (typeWords w).length :=
  List.length_pos_of_mem (((type_words w).2.2 w).mpr (List.Perm.refl _))

theorem type_lower (L : Log K) (ok : p.Valid)
    (hw : Binary w) (he : (List.ofFn w).count 3 = (counts p e s).exchange) :
    earned L p e s - (19+4*L.ln ((s:K)+1)) ≤
      L.ln ((typeWords w).length:K) + base L (mult p e) w := by
  obtain ⟨v,hv⟩ := exists_labels (count_fits ok e s)
  have m := (mult_range ok e).1
  have hm : 0 < mult p e-1 := by omega
  have h := (compare (mult p e-1) hw (hv.four.trans he.symm)).2
  rw [hv.one,show mult p e-1+2 = mult p e+1 by omega] at h
  have h₁ := Nat.pow_pos (n:=(counts p e s).first s) hm
  have h₂ := Nat.pow_pos (n:=(List.ofFn w).count 0) (Nat.succ_pos (mult p e))
  have g := log_mono L (cast_pos (Nat.mul_pos (words_pos v) h₁)) (cast_le h)
  rw [Semiring.natCast_mul,Semiring.natCast_mul,
    log_mul L (cast_pos (words_pos v)) (cast_pos h₁),
    log_mul L (cast_pos (words_pos w)) (cast_pos h₂),
    log_nat_pow L hm,log_nat_pow L (Nat.succ_pos _)] at g
  have lo := Population.type_lower L (count_law ok e s) hv
  change _ ≤ _ + info L p e s at lo
  rw [info_identity L ok,gainBase] at lo
  unfold base
  grind

/-- Relative lengths of the two children of X, in units of the decrement. -/
def childUnits (u : Nat) (e : Bool) (j : Fin 4) : Nat := if e ∧ j = 3 then u else u-1

theorem units_prod (u : Nat) (e : Bool) (l : Letters) :
    (l.map (childUnits u e)).prod =
    (u-1)^(l.length - (if e then l.count 3 else 0)) * u^(if e then l.count 3 else 0) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have h : l.count 3 ≤ l.length := List.count_le_length
    have e₁ : l.length+1-l.count 3 = l.length-l.count 3+1 := by omega
    cases e <;> by_cases hj : j = 3 <;>
      simp [ih,childUnits,hj,e₁,Nat.pow_succ] <;> grind

theorem units_sum (ok : p.Valid) (e : Bool) :
    (mult p e-1+2)*childUnits p.u e 0 + childUnits p.u e 3 = (mult p e-1+1)*p.u := by
  have := ok.1
  have m := (mult_range ok e).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ mult p e),
    show mult p e - 1 + 2 = mult p e + 1 by omega]
  let x := p.u-2
  cases e <;> simp [childUnits,mult] <;>
    rw [show p.u-1 = x+1 by omega,show p.u = x+2 by omega] <;>
    first | rw [show 2*(x+2)-1 = 2*x+3 by omega]; grind
          | rw [show 2*(x+2)-2 = 2*x+2 by omega]; grind

theorem type_upper (L : Log K) (ok : p.Valid)
    (hw : Binary w) (he : (List.ofFn w).count 3 = (counts p e s).exchange) :
    L.ln ((typeWords w).length:K) + base L (mult p e) w ≤ earned L p e s := by
  have m := (mult_range ok e).1
  have hu := ok.1
  have hv : 0 < mult p e := by omega
  have h₁ : 0 < p.u-1 := by omega
  have h₂ : 0 < p.u := by omega
  let j := if e then (counts p e s).exchange else 0
  have hj : j ≤ s := by
    have c := count_fits ok e s
    unfold Counts.Fits at c
    unfold j
    split <;> omega
  have f := volume (childUnits p.u e) hw (units_sum ok e)
    (show (typeWords w).length^1 ≤ (typeWords w).length by simp)
  rw [Nat.pow_one,Nat.sub_add_cancel hv,show mult p e-1+2 = mult p e+1 by omega,
    ← List.map_ofFn,units_prod,List.length_ofFn,he] at f
  have a := Nat.pow_pos (n:=(List.ofFn w).count 0) (Nat.succ_pos (mult p e))
  have b := Nat.pow_pos (n:=s-j) h₁
  have c := Nat.pow_pos (n:=j) h₂
  have g := log_mono L (cast_pos (Nat.mul_pos (words_pos w) (Nat.mul_pos a (Nat.mul_pos b c))))
    (cast_le f)
  simp only [Semiring.natCast_mul] at g
  rw [log_mul L (cast_pos (words_pos w)) (mul_pos (cast_pos a) (mul_pos (cast_pos b) (cast_pos c))),
    log_mul L (cast_pos a) (mul_pos (cast_pos b) (cast_pos c)),
    log_mul L (cast_pos b) (cast_pos c),
    log_mul L (cast_pos (Nat.pow_pos hv)) (cast_pos (Nat.pow_pos h₂)),
    log_nat_pow L (Nat.succ_pos _),log_nat_pow L h₁,log_nat_pow L h₂,log_nat_pow L hv,
    log_nat_pow L h₂,cast_sub hj] at g
  have q : Gains.step L (frac K p) = L.ln (p.u:K) - L.ln ((p.u-1:Nat):K) := by
    simpa [Pair.before,Pair.after,frac] using
      (step_log L (p:=⟨p.u,1⟩) ⟨hu,Nat.one_pos⟩)
  have t : (j:K) = if e then ((counts p e s).exchange:K) else 0 := by
    cases e <;> simp [j,Semiring.natCast_zero]
  rw [t] at g
  rw [base,earned,q]
  grind

theorem gain_bounds (L : Log K) (hn : 0 < n) (ok : p.Valid)
    (hw : Binary w) (he : (List.ofFn w).count 3 = (counts p e s).exchange) :
    let gain := (digits w n:K)*((n:K)*L.ln 2) + base L (mult p e) w
    earned L p e s - omitted L n s ≤ gain ∧ gain ≤ earned L p e s := by
  have h₁ := type_lower L ok hw he
  have h₂ := type_upper L ok hw he
  have h := log_digits L hn w
  unfold omitted
  grind

end ThinMatmul.BinaryBatch
