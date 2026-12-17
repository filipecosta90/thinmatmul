import ThinMatmul.BinarySplit

/-! Kernel, integral lifts and the diagonal actions. Reading the middle
interval in reverse order makes its action the transposed shift. -/
namespace ThinMatmul.BinarySplit
open Lean.Grind AddCommGroup AddCommMonoid ThinMatmul.PolynomialSplit
universe u
variable {K : Type u} [AddCommGroup K] {n r b c m t : Nat}

def Q (r b c : Nat) (g : Rows K (n+1)) := middle b c (combine r n g)

def lift (r n b c : Nat) (z : Poly K) :=
  merge r n (pack b c 0 0 z) 0

def pull (r : Nat) (g : Rows K (n+1)) :=
  backwards r (n+1) g (-(drop ((n+1)*r) (combine r n g)))

/-- Remove the quotient component before solving for ordinary coordinates. -/
def corrected (r b c : Nat) (g : Rows K (n+1)) :=
  pull r (g - lift r n b c (Q r b c g))

theorem pull_U (le : b ≤ (n+1)*r) {f : Rows K (n+2)} (h : Fits b f) :
    pull r (U r f) = f := by
  have e : drop ((n+1)*r) (f 0) = 0 := by
    funext i
    exact h 0 _ (by omega)
  unfold pull
  rw [telescope,drop_sub,e,drop_shift,sub_eq_add_neg,zero_add,neg_neg,backwards_U]

theorem Q_U (size : (n+1)*r = b+c) {f : Rows K (n+2)} (h : Fits b f) :
    Q r b c (U r f) = 0 := by
  unfold Q
  rw [telescope]
  funext i
  by_cases hi : i < c
  · simp only [middle,hi,ite_true,sub_at,h 0 (b+c-1-i) (by omega),shift,
      show ¬ (n+1)*r ≤ b+c-1-i by omega,ite_false,sub_self,zero_at]
  · simp [middle,hi]

theorem Q_add (r b c : Nat) (g h : Rows K (n+1)) :
    Q r b c (g + h) = Q r b c g + Q r b c h := by rw [Q,combine_add,middle_add]; rfl

theorem Q_sub (r b c : Nat) (g h : Rows K (n+1)) :
    Q r b c (g - h) = Q r b c g - Q r b c h := by
  apply (add_left_inj (Q r b c h)).mp
  rw [← Q_add,sub_add_cancel,sub_add_cancel]

theorem lift_add (r n b c : Nat) (z w : Poly K) :
    lift r n b c (z+w) = lift r n b c z + lift r n b c w := by
  simp only [lift,← merge_add,← pack_add,add_zero]

theorem Q_lift (r n b : Nat) {z : Poly K} (h : Short c z) :
    Q r b c (lift r n b c z) = z := by simp only [Q,lift,combine_merge,pack_middle h]

theorem fits_lift (size : (n+1)*r = b+c) (z : Poly K) :
    Fits (b+r) (lift r n b c z) := by
  apply fits_merge _ (fits_zero _ _)
  rw [show b+(n+1)*r = 2*b+c by omega]
  exact short_pack _ _ _ (short_zero _)

/-- Starting with the last polynomial gives a solution of the
difference equations. If the middle coefficients vanish, its first
polynomial has length b. All remaining lengths then follow forwards. -/
theorem kernel (size : (n+1)*r = b+c) {g : Rows K (n+1)} (hg : Fits (b+r) g) :
    Q r b c g = 0 ↔ ∃ f, Fits b f ∧ U r f = g := by
  constructor
  · intro h
    have e : U r (pull r g) = g := U_backwards ..
    refine ⟨pull r g,forward_lengths (by rw [e]; exact hg) ?_,e⟩
    have u := telescope r (pull r g)
    rw [e, pull, end_backwards] at u
    intro i hi
    have eq := congrFun u i
    rw [sub_at,shift] at eq
    by_cases low : i < (n+1)*r
    · have zero := congrFun h (b+c-1-i)
      simp only [Q,middle,ite_eq_left (show b+c-1-i < c by omega),
        show b+c-1-(b+c-1-i) = i by omega,zero_at] at zero
      rw [ite_eq_right (by omega),zero,sub_eq_add_neg,neg_zero,add_zero] at eq
      exact eq.symm
    · rw [ite_eq_left (by omega),neg_at,drop,show (n+1)*r+(i-(n+1)*r) = i by omega,
        sub_eq_add_neg,neg_neg] at eq
      exact (add_left_inj _).mp (eq.symm.trans (zero_add _).symm)
  · rintro ⟨f,hf,rfl⟩
    exact Q_U size hf

theorem full (size : b = (n+1)*r) {g : Rows K (n+1)} (hg : Fits (b+r) g) :
    ∃ f, Fits b f ∧ U r f = g ∧ ∀ v, Fits b v → U r v = g → v = f := by
  obtain ⟨f,hf,e⟩ := (kernel (c := 0) (by omega) hg).mp (by funext i; simp [Q,middle])
  exact ⟨f,hf,e,fun v hv h => injective (by omega) hv hf (h.trans e.symm)⟩

theorem decomposition (size : (n+1)*r = b+c) {g : Rows K (n+1)} (hg : Fits (b+r) g) :
    ∃ f z, Fits b f ∧ Short c z ∧ U r f + lift r n b c z = g ∧
      ∀ v w, Fits b v → Short c w → U r v + lift r n b c w = g → v = f ∧ w = z := by
  let z := Q r b c g
  have hz : Short c z := short_middle _ _ _
  have hs := hg.sub (fits_lift size z)
  obtain ⟨f,hf,e⟩ := (kernel size hs).mp (by rw [Q_sub,Q_lift _ _ _ hz]; exact sub_self _)
  have sum : U r f + lift r n b c z = g := by rw [e,sub_add_cancel]
  refine ⟨f,z,hf,hz,sum,?_⟩
  intro v w hv hw h
  have eq := congrArg (Q r b c) h
  rw [Q_add,Q_U size hv,Q_lift _ _ _ hw,zero_add] at eq
  change w = z at eq
  subst w
  exact ⟨injective (by omega) hv hf ((add_left_inj _).mp (h.trans sum.symm)),rfl⟩

theorem two_diagonal_blocks (size : (n+1)*r = b+c+m) (ht : t ≤ m)
    {f : Rows K (n+2)} (hf : Fits b f) {z : Poly K} (_hz : Short (c+m) z) :
    pull r (shiftRows t (U r f)) = shiftRows t f ∧
    Q r (b+m) c (shiftRows t (U r f)) = 0 ∧
    Q r (b+m) c (shiftRows t (lift r n b (c+m) z)) = transpose c t z := by
  rw [U_shift]
  refine ⟨pull_U (by omega) (hf.shifted ht),Q_U (by omega) (hf.shifted ht),?_⟩
  rw [Q,combine_shift,lift,combine_merge,middle_shift ht]

end ThinMatmul.BinarySplit
