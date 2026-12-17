import RamInstall

/-! Charge the compiled named backend at its single root request.
The resulting deadline applies directly to the code that evaluates
the inputs, including the polynomial-basis preparation or signed
conversions when those are needed. -/
namespace ThinMatmul.WordRAM.Backend
open PackedRam (lanes)
open Real Filter
variable {A B γ X : ℝ} {t G κ : ℕ}

def Installed {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (gen : Backend) (valid : Valid l) (W h C D t d e f G κ extra L : ℕ) : Prop :=
  ∃ u, build gen.issue valid W h C D t d e f = some u ∧
    gen.Invoice (request d e f (lanes h (lengthBits 0 l)) t D)
      u.body W (G*(u.a*u.c)^κ) (u.time h t l.length (lengthBits 0 l) d e f + extra) L

theorem big_root (ha : 0 < A) (ht : 0 < t) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, m ≤ root ⌈(N:ℝ)^A⌉₊ t := by
  have inc : Tendsto (fun N : ℕ => (N:ℝ)^A) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [inc.eventually (eventually_gt_atTop ((m^t:ℕ):ℝ))] with N lt
  have le := Nat.cast_lt (α:=ℝ) |>.mp (lt.trans_le (Nat.le_ceil _))
  have r := (root_ok ((Nat.zero_le _).trans_lt le) ht).1
  by_contra! h
  exact (not_lt.mpr (r.trans (Nat.pow_le_pow_left h.le t))) le

theorem accounted_times (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : κ+4 ≤ t) (G : ℕ) :
    ∃ (D C w C₁ w₁ K₁ : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ gen : Backend,
      (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        gen.Meets (request d e f (lanes h (r*PackedRam.width p)) t D) →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
          PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
          gen.Installed (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f G κ
            (Monic.prepare r) L) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (WordRAM.volume l:ℝ) ≤ (N:ℝ)^X →
          gen.Meets (request d e f (lanes h (lengthBits 0 l)) t D) →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 (WordRAM.volume l)/logb 2 N) ∧
          Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
          gen.Installed valid (2^(w*h)) h C D t d e f G κ 0 L) ∧
      (∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
        gen.Meets (request d e f 1 t D) →
        Space N (windowRatio B) C₁ h d f (K₁*(d*f)) w₁ ∧
        Signed.IntegerRun gen.issue (2^(w₁*h)) h C₁ D H t d e f 1 (K₁*(d*f)) ∧
        gen.Installed (Monic.data_valid (Signed.legal h e H)) (2^(w₁*h)) h C₁ D t d e f
          G κ (32*(d*e + e*f + d*f)) (K₁*(d*f))) := by
  have ht' : 0 < t := by omega
  obtain ⟨D,C,w,C₁,w₁,K₁,K,start⟩ := generated_times ha hb hg gap hx ht' 1
  refine ⟨D,C,w,C₁,w₁,K₁,K,?_⟩
  filter_upwards [start,big_root ha ht' (Named.price D G),eventually_gt_atTop 0]
    with N times big pos
  intro e he le d f h gen
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hf : 0 < f := Nat.ceil_pos.mpr (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro p r hp hr bound good
    rw [← Monic.digits_bits hp r] at good
    obtain ⟨src,full,eq⟩ := agreement (C:=C) (W:=2^(w*h)) (Monic.digits_valid hp r) good
    obtain ⟨L,room,price,res⟩ := (times e he le src full).1 p r hp hr bound
    have exactRun : PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L := by
      simp only [PolynomialRun,polynomial,dite_eq_left hp,executeBy] at res ⊢
      rw [← eq]
      exact res
    refine ⟨L,room,price,exactRun,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := exactRun.1
    refine ⟨u,hit,ledger ht hd hf hit good rfl rfl big
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [Monic.digits_len,Monic.digits_bits]
    intro z pay
    rw [← add_assoc]
    exact deadline z pay
  · intro U inst l valid hs bound good
    obtain ⟨src,full,eq⟩ := agreement (C:=C) (W:=2^(w*h)) valid good
    obtain ⟨L,room,price,res⟩ := (times e he le src full).2.1 U l valid hs bound
    have exactRun : Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L := by
      simp only [Produced,executeBy] at res ⊢
      rw [← eq]
      exact res
    refine ⟨L,room,price,exactRun,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := exactRun.1
    refine ⟨u,hit,ledger ht hd hf hit good rfl rfl big
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [add_zero]
    exact deadline
  · intro H bound good
    rw [← Signed.one_lane h e H] at good
    obtain ⟨src,full,eq⟩ := agreement (C:=C₁) (W:=2^(w₁*h))
      (Monic.data_valid (Signed.legal h e H)) good
    obtain ⟨room,res⟩ := (times e he le src full).2.2 H bound
    have exactRun : Signed.IntegerRun gen.issue (2^(w₁*h)) h C₁ D H t d e f 1 (K₁*(d*f)) := by
      simp only [Signed.IntegerRun,Signed.integer,executeBy] at res ⊢
      rw [← eq]
      exact res
    refine ⟨room,exactRun,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := exactRun.1
    refine ⟨u,hit,ledger ht hd hf hit good rfl rfl big
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [Signed.data_bits]
    intro z pay
    rw [← add_assoc]
    exact deadline z pay

end ThinMatmul.WordRAM.Backend
