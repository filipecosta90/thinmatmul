import UniformShapeReceipt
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

attribute [local irreducible] Mesh.build WordRAM.root Mesh.charge Mesh.power

theorem Room.program {P : ParserCharge} {T : Tariff} {w C n e : ℕ} {M ε : ℝ}
    (r : Room P T C w n M) (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hp : 0<ε)
    (cap : ε≤A*B/2) (he : 0<e) (le : (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε)) :
    Proof P T C (cut 1 n) (2^(w*cut 1 n)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ (amount M n) := by
  let x := logb 2 n
  let u := error M x
  have bill : Paid P T A (logb 2 e/x) B x u := r.pay _ _ _ ha hb ab hp cap e he le
  have hx : 0<x := logb_pos (by norm_num : (1:ℝ)<2) r.big
  have nn := zero_lt_one.trans r.big
  let t := power P T+3
  have ht : 0<t := by unfold t;omega
  have b := paid_cover bill hx he r.limit
  obtain ⟨df,_⟩ := Field.volume (side_pos _) (side_pos _) (side_pos _) ht bill.1
    (scale_le ht A _) (scale_le ht B _) bill.2.1
  rw [←side_eq nn A,←side_eq nn B]
  refine ⟨side_pos _,he,side_pos _,df,r.hh,r.budget A B ab,r.room,b,?_⟩
  change ((Mesh.build (root (side (A*x)) t) (root e t)
    (root (side (B*x)) t)).P.work:ℝ)^t ≤ (2:ℝ)^(u*x)
  rw [root_side ht,inner_root ht he hx,root_side ht]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) bill.2.1 t).trans
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact le_of_eq (by change (2:ℝ)^(u*(x/t)*t) = _;congr 1;field_simp)

theorem ring_program (P : ParserCharge) (T : Tariff) (ha : 0<A) (hb : 0<B)
    (ab : A+B=2) (hx : 0≤X) :
    ∃ (C w : ℕ) (M : ℝ), 4≤w ∧ 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let h := cut 1 n
      logb 2 n ≤ windowRatio 1*((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
      ∀ (U : Type) [AddCommGroup U] (l : List (Digit U)),
        ∀ valid : Valid l, 0<lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
        RingProgram P T C h (2^(w*h)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ valid (amount M n) := by
  let C := ⌈2*X*windowRatio 1⌉₊
  obtain ⟨w,M,large,hm,ready⟩ := setup P T C
  refine ⟨C,w,M,large,hm,?_⟩
  filter_upwards [ready] with n r
  refine ⟨r.lower,r.upper,?_⟩
  intro ε hp cap e he le U inst l valid hs bound
  have vol : (0:ℝ)<volume l := by exact_mod_cast (volume_bounds l).1
  have fit := bit_capacity r.big r.hl (volume_log l).2 vol X hx bound
  exact (r.program ha hb ab hp cap he le).ring r.limit valid hs fit

theorem signed_program (P : ParserCharge) (T : Tariff) (ha : 0<A) (hb : 0<B)
    (ab : A+B=2) (hx : 0≤X) :
    ∃ (C w : ℕ) (M : ℝ), 4≤w ∧ 0≤M ∧ ∀ᶠ n : ℕ in atTop,
      let h := cut 1 n
      logb 2 n ≤ windowRatio 1*((w*h:ℕ):ℝ) ∧ ((w*h:ℕ):ℝ) ≤ w*logb 2 n ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 → ∀ e : ℕ, 0<e → (e:ℝ) ≤ (n:ℝ)^(A*B/2-ε) →
      ∀ H : ℕ, (H:ℝ) ≤ (n:ℝ)^X →
        SignedProgram P T C h (2^(w*h)) ⌈(n:ℝ)^A⌉₊ e ⌈(n:ℝ)^B⌉₊ H (amount M n) := by
  let C := expBits (windowRatio 1) 1 + expBits (windowRatio 1) X
  obtain ⟨w,M,large,hm,ready⟩ := setup P T (3*C+2)
  refine ⟨3*C+2,w,M,large,hm,?_⟩
  filter_upwards [ready] with n r
  refine ⟨r.lower,r.upper,?_⟩
  intro ε hp cap e he le H bound
  have mid : (e:ℝ) ≤ (n:ℝ)^(1:ℝ) :=
    le.trans (rpow_le_rpow_of_exponent_le r.big.le (by nlinarith [sq_nonneg (A-B)]))
  obtain ⟨small,size⟩ := input_capacity r.big r.hl zero_le_one hx mid bound
  have nn := zero_lt_one.trans r.big
  have hh := logb_pos (by norm_num : (1:ℝ)<2) r.big
  obtain ⟨left,right⟩ := fits ha hb ab hh hp.le he (le.trans_eq (scale nn _).symm)
  rw [side_eq nn] at left right
  exact (r.program ha hb ab hp cap he le).signed r.limit left right small size

end ThinMatmul.Aspect.Mesh.Transition
