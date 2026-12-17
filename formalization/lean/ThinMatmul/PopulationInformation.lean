import ThinMatmul.PopulationFactorial

/-!
A finite version of the type estimate in Appendix B for the
distributions of Lemma B.2. The sum of probabilities of all words
of the required type lies between exp(−19)/(s+1)⁴ and 1.
-/
namespace ThinMatmul.Population
open Lean.Grind OrderedRing Gains ThinMatmul.Dyadic Interpolate
universe v
variable {K : Type v} [Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [OrderedRing K]
variable {s n : Nat} {x y z : K} {c : Counts} {w : Labels s}

structure Represents (w : Labels s) (c : Counts) : Prop where
  one : (List.ofFn w).count 0 = c.first s
  two : (List.ofFn w).count 1 = c.middle
  three : (List.ofFn w).count 2 = c.middle
  four : (List.ofFn w).count 3 = c.exchange

theorem exists_labels (h : c.Fits s) : ∃ w : Labels s, Represents w c := by
  obtain ⟨w,a,b,d,e⟩ := counts_labels h
  exact ⟨w,a,b,d,e⟩

structure Rounded (s : Nat) (c : Counts) (x y z : K) : Prop where
  fits : c.Fits s
  large : 1 ≤ 4*x
  positive : 0 < y
  exchange : 0 < z
  normalized : x+y+y+z = 1
  floorY : Floor c.middle ((s:K)*y)
  floorZ : Floor c.exchange ((s:K)*z)

def probability (x y z : K) (l : Letters) :=
  x^(l.count 0) * y^(l.count 1) * y^(l.count 2) * z^(l.count 3)

def law (x y z : K) (a : Fin 4) : K :=
  if a = 0 then x else if a = 3 then z else y

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem probability_erase {l : Letters} {a : Fin 4} (h : a ∈ l) :
    probability x y z l = law x y z a * probability x y z (l.erase a) := by
  have e (b : K) : b^(l.count a) = b^(l.count a - 1)*b := by
    have hm := List.count_pos_iff.mpr h
    rw [← Semiring.pow_succ,Nat.sub_add_cancel hm]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by simpa [alphabet] using alphabet_all a
  rcases ha with rfl|rfl|rfl|rfl <;>
    simp [probability,law] <;> first | rw [e x]; grind | rw [e y]; grind | rw [e z]; grind

theorem type_mass (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : x+y+y+z = 1)
    {l : Letters} (hl : l.length = n) :
    ((arrangements n l).length:K)*probability x y z l ≤ 1 := by
  induction n generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl]
    simp only [arrangements,List.length_cons,List.length_nil,probability,
      List.count_nil,Semiring.pow_zero]
    grind
  | succ n ih =>
    let part := fun a => if a ∈ l then (arrangements n (l.erase a)).map (a :: ·) else []
    have h (a : Fin 4) : ((part a).length:K)*probability x y z l ≤ law x y z a := by
      have h₀ : 0 ≤ law x y z a := by unfold law; split <;> grind
      by_cases ha : a ∈ l
      · have he : (l.erase a).length = n := by rw [List.length_erase_of_mem ha,hl,Nat.add_sub_cancel]
        have q := mul_le_mul_of_nonneg_left (ih he) h₀
        rw [Semiring.mul_one] at q
        simp only [part,ite_eq_left ha,List.length_map,probability_erase ha]
        rwa [← Semiring.mul_assoc,CommRing.mul_comm _ (law x y z a),Semiring.mul_assoc]
      · simp only [part,ite_eq_right ha,List.length_nil]
        rw [Semiring.natCast_zero,Semiring.zero_mul]
        exact h₀
    have r := OrderedAdd.add_le_add (h 0) (OrderedAdd.add_le_add (h 1)
      (OrderedAdd.add_le_add (h 2) (h 3)))
    change ((alphabet.flatMap part).length:K)*_ ≤ _
    simp only [List.length_flatMap,alphabet,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Semiring.natCast_add,Semiring.right_distrib]
    rw [show law x y z 0 + (law x y z 1 + (law x y z 2 + law x y z 3)) = 1 by
      simp [law]; grind] at r
    exact r

def information (L : Log K) (s : Nat) (c : Counts) (x y z : K) :=
  (c.first s:K)*L.ln x + c.middle*L.ln y + c.middle*L.ln y + c.exchange*L.ln z

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem label_sum (h : c.Fits s) :
    (c.first s:K) + c.middle + c.middle + c.exchange = (s:K) := by
  have e := congrArg (fun n : Nat => (n:K)) (counts_sum h)
  simpa only [Semiring.natCast_add] using e

theorem type_upper (L : Log K) (h : Rounded s c x y z) (hw : Represents w c) :
    L.ln ((typeWords w).length:K) + information L s c x y z ≤ 0 := by
  have hx : 0 < x := by have := h.large; grind
  have hy := h.positive
  have hz := h.exchange
  have h0 := type_mass hx hy hz h.normalized (l:=List.ofFn w) List.length_ofFn
  rw [← exact_words w] at h0
  have hp (u : K) (hu : 0 < u) (n : Nat) : 0 < u^n := by
    induction n with
    | zero => rw [Semiring.pow_zero]; grind
    | succ n ih => rw [Semiring.pow_succ]; exact mul_pos ih hu
  have hm : 0 < (typeWords w).length :=
    List.length_pos_of_mem (((type_words w).2.2 w).mpr (List.Perm.refl _))
  unfold probability at h0
  rw [hw.one,hw.two,hw.three,hw.four] at h0
  have p₁ := mul_pos (hp x hx (c.first s)) (hp y hy c.middle)
  have p₂ := mul_pos p₁ (hp y hy c.middle)
  have p₃ := mul_pos p₂ (hp z hz c.exchange)
  have e := log_mono L (mul_pos (cast_pos hm) p₃) h0
  rw [L.one, log_mul L (cast_pos hm) p₃, log_mul L p₂ (hp _ hz _),
    log_mul L p₁ (hp _ hy _),log_mul L (hp _ hx _) (hp _ hy _),
    log_pow L hx,log_pow L hy,log_pow L hz] at e
  exact e

theorem type_lower (L : Log K) (h : Rounded s c x y z) (hw : Represents w c) :
    -(19+4*L.ln ((s:K)+1)) ≤ L.ln ((typeWords w).length:K) + information L s c x y z := by
  have hf := h.fits
  have hsum := counts_sum hf
  by_cases e : s = 0
  · have h₁ : c.first s = 0 := by omega
    have h₂ : c.middle = 0 := by omega
    have h₃ : c.exchange = 0 := by omega
    have hm : 0 < (typeWords w).length :=
      List.length_pos_of_mem (((type_words w).2.2 w).mpr (List.Perm.refl _))
    have := log_nat_nonneg L hm
    rw [information,h₁,h₂,h₃]
    subst s
    rw [Semiring.natCast_zero,show (0:K)+1 = 1 by grind,L.one]
    grind
  have hs : 0 < s := by omega
  have h₀ : 0 ≤ (s:K) := natCast_nonneg
  have hx := h.large
  have hy := h.floorY
  have hz := h.floorZ
  have ht := h.normalized
  have hc := label_sum (K:=K) hf
  have e₁ : (s:K)*x+s*y+s*y+s*z = s := by grind
  have cap : (c.first s:K) ≤ 4*((s:K)*x) := by
    have := mul_le_mul_of_nonneg_left hx h₀
    have he := cast_le (K:=K) (show c.first s ≤ s by omega)
    rw [show 4*((s:K)*x) = (s:K)*(4*x) by grind]
    grind
  have sl : (c.first s:K)+1 ≤ (s:K)*x+4 := by unfold Floor at *; grind
  have a := coordinate_loss L hs (show c.first s ≤ s by omega) (by grind) (by grind) sl cap
  have b := coordinate_loss (A:=1) (E:=1) L hs (show c.middle ≤ s by omega)
    h.positive (by grind) (by unfold Floor at hy; grind) (by unfold Floor at hy; grind)
  have d := coordinate_loss (A:=1) (E:=1) L hs (show c.exchange ≤ s by omega)
    h.exchange (by grind) (by unfold Floor at hz; grind) (by unfold Floor at hz; grind)
  have t := mul_count L w
  rw [hw.one,hw.two,hw.three,hw.four] at t
  have f := (lf_bounds L s).1
  have g : (s:K)*L.ln (s:K) = (c.first s:K)*L.ln (s:K)+c.middle*L.ln (s:K)+
      c.middle*L.ln (s:K)+c.exchange*L.ln (s:K) := by grind
  unfold information
  grind

end ThinMatmul.Population
