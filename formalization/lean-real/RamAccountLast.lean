import RamAccount

/-! The same search-free backend can provide the transposed small
template used when the final dimension is thin. -/
namespace ThinMatmul.WordRAM.Backend
open PackedRam (lanes)
open Real Filter
variable {γ X : ℝ} {t κ : ℕ}

def LastInstalled {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (gen : Backend) (valid : Valid l) (W h C D t n m G κ extra L : ℕ) : Prop :=
  ∃ u, build (Last.permute gen.issue) valid W h C D t n m n = some u ∧
    gen.Invoice (request n m n (lanes h (lengthBits 0 l)) t D).transposed
      u.body W (G*(u.a*u.c)^κ) (Last.elapsed u h t l.length (lengthBits 0 l) n m + extra) L

theorem accounted_last (hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X)
    (ht : κ+4 ≤ t) (G : ℕ) :
    ∃ (D C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := measured n n
    ∀ gen : Backend,
      (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
        gen.Meets (request n m n (lanes h (r*PackedRam.width p)) t D).transposed →
        ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
          (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
          Last.UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled (Monic.digits_valid hp r) (2^(w*h)) h C D t n m G κ
            (Monic.prepare r) L) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (WordRAM.volume l:ℝ) ≤ (n:ℝ)^X →
          gen.Meets (request n m n (lanes h (lengthBits 0 l)) t D).transposed →
        ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
          (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 (WordRAM.volume l)/logb 2 n) ∧
          Last.Made gen.issue valid (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled valid (2^(w*h)) h C D t n m G κ 0 L) := by
  have ht' : 0 < t := by omega
  obtain ⟨D,C,w,K,start⟩ := Last.generated_times hg gap hx ht' 1
  refine ⟨D,C,w,K,?_⟩
  filter_upwards [start,big_root (A:=1) zero_lt_one ht' (Named.price D G),eventually_gt_atTop 0]
    with n times big pos
  simp only [Real.rpow_one,Nat.ceil_natCast] at big
  intro m hm le h gen
  constructor
  · intro p r hp hr bound good
    rw [← Monic.digits_bits hp r] at good
    obtain ⟨src,full,eq⟩ := turned (C:=C) (W:=2^(w*h)) (Monic.digits_valid hp r) good
    obtain ⟨L,room,price,res⟩ := (times m hm le src full).1 p r hp hr bound
    have exactRun : Last.UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L := by
      simp only [Last.UsingPolynomial,Last.polynomial,dite_eq_left hp,Last.contractBy] at res ⊢
      rw [← eq]
      exact res
    refine ⟨L,room,price,exactRun,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := exactRun.1
    refine ⟨u,hit,ledger ht pos pos hit good rfl rfl big
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [Monic.digits_len,Monic.digits_bits]
    intro z pay
    rw [← add_assoc]
    exact deadline z pay
  · intro U inst l valid hs bound good
    obtain ⟨src,full,eq⟩ := turned (C:=C) (W:=2^(w*h)) valid good
    obtain ⟨L,room,price,res⟩ := (times m hm le src full).2 U l valid hs bound
    have exactRun : Last.Made gen.issue valid (2^(w*h)) h C D t n m 1 L := by
      simp only [Last.Made,Last.contractBy] at res ⊢
      rw [← eq]
      exact res
    refine ⟨L,room,price,exactRun,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := exactRun.1
    refine ⟨u,hit,ledger ht pos pos hit good rfl rfl big
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [add_zero]
    exact deadline

end ThinMatmul.WordRAM.Backend
