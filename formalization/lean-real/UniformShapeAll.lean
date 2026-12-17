import UniformShapeInput
/-! The same word length, exponent constant and minimum input size work
for every gap all the way to zero. All dimensions fed to the template
compiler are recovered by bounded integer searches. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open Real Filter WordRAM Straight
variable {A B X : ℝ}

theorem ring_all (P : ParserCharge) (T : Tariff) (ha : 0<A) (hb : 0<B)
    (ab : A+B=2) (hx : 0≤X) :
    ∃ (C w : ℕ) (M : ℝ), 4≤w ∧ 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let h := cut 1 n
      logb 2 n ≤ windowRatio 1*((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
      ∀ (U : Type) [AddCommGroup U] (l : List (Digit U)),
        Valid l → 0<lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
        RingTape P T C h (2^(w*h)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ l (amount M n) := by
  let C := ⌈2*X*windowRatio 1⌉₊
  obtain ⟨w,M,large,hm,ready⟩ := setup P T C
  refine ⟨C,w,M,large,hm,?_⟩
  filter_upwards [ready] with n r
  refine ⟨r.lower,r.upper,?_⟩
  intro ε hp cap e he le U inst l valid hs bound
  have vol : (0:ℝ)<volume l := by exact_mod_cast (volume_bounds l).1
  have fit := bit_capacity r.big r.hl (volume_log l).2 vol X hx bound
  exact r.packed ha hb ab hp cap he le valid hs fit

theorem signed_all (P : ParserCharge) (T : Tariff) (ha : 0<A) (hb : 0<B)
    (ab : A+B=2) (hx : 0≤X) :
    ∃ (C w : ℕ) (M : ℝ), 4≤w ∧ 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let h := cut 1 n
      logb 2 n ≤ windowRatio 1*((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
      ∀ H : ℕ, (H:ℝ) ≤ (n:ℝ)^X →
        SignedTape P T C h (2^(w*h)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ H (amount M n) := by
  let C := expBits (windowRatio 1) 1 + expBits (windowRatio 1) X
  obtain ⟨w,M,large,hm,ready⟩ := setup P T (3*C+2)
  refine ⟨3*C+2,w,M,large,hm,?_⟩
  filter_upwards [ready] with n r
  refine ⟨r.lower,r.upper,?_⟩
  intro ε hp cap e he le H bound
  have mid : (e:ℝ) ≤ (n:ℝ)^(1:ℝ) :=
    le.trans (rpow_le_rpow_of_exponent_le r.big.le (by nlinarith [sq_nonneg (A-B)]))
  obtain ⟨small,size⟩ := input_capacity r.big r.hl zero_le_one hx mid bound
  exact r.signed ha hb ab hp cap he le small size

end ThinMatmul.Aspect.Mesh.Transition
