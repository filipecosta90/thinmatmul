import RamDebited

/-! The supplier is fixed before the exponent in the setup estimate.
The output gives the charged tape and the result of running it. -/
namespace ThinMatmul.WordRAM
open Real Filter PackedRam
variable {A B γ X : ℝ} {t κ G D : ℕ} {src : Supplier} {cost : Tariff}

def Metered (src : Supplier) (D t : ℕ) (cost : Tariff) (A B γ X : ℝ) : Prop :=
    ∃ (C w C₁ w₁ K₁ : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
          (let gen := src.middle.backend;
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
            gen.Paid (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f cost
              (Monic.prepare r) L)) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
          (let gen := src.middle.backend;
            Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
            gen.Paid valid (2^(w*h)) h C D t d e f cost 0 L)) ∧
      (∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
        Space N (windowRatio B) C₁ h d f (K₁*(d*f)) w₁ ∧
        (let gen := src.middle.backend;
          Signed.IntegerRun gen.issue (2^(w₁*h)) h C₁ D H t d e f 1 (K₁*(d*f)) ∧
          gen.Paid (Monic.data_valid (Signed.legal h e H)) (2^(w₁*h)) h C₁ D t d e f
            cost (32*(d*e + e*f + d*f)) (K₁*(d*f))))

theorem Clocks.debit (c : Clocks src D G κ t A B γ X) (le : cost.Fits G κ) :
    Metered src D t cost A B γ X := by
  obtain ⟨C,w,C₁,w₁,K₁,K,run⟩ := c
  refine ⟨C,w,C₁,w₁,K₁,K,?_⟩
  filter_upwards [run] with N clock
  intro e he fit
  obtain ⟨p,r,z⟩ := clock e he fit
  refine ⟨?_,?_,?_⟩
  · intro i j hi hj sm
    obtain ⟨L,a,b,c⟩ := p i j hi hj sm
    exact ⟨L,a,b,c.actual.1,c.actual.2.debit le⟩
  · intro U inst l v pos small
    obtain ⟨L,a,b,c⟩ := r U l v pos small
    exact ⟨L,a,b,c.actual.1,c.actual.2.debit le⟩
  · intro m sm
    obtain ⟨a,c⟩ := z m sm
    exact ⟨a,c.actual.1,c.actual.2.debit le⟩

namespace Last
def Metered (src : Supplier) (D t : ℕ) (cost : Tariff) (γ X : ℝ) : Prop :=
    ∃ (C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := measured n n
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
        (let gen := src.last.backend;
          UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L ∧
          gen.LastPaid (Monic.digits_valid hp r) (2^(w*h)) h C D t n m cost
            (Monic.prepare r) L)) ∧
    (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
        0 < lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume l)/logb 2 n) ∧
        (let gen := src.last.backend;
          Made gen.issue valid (2^(w*h)) h C D t n m 1 L ∧
          gen.LastPaid valid (2^(w*h)) h C D t n m cost 0 L))

theorem Clocks.debit (c : Clocks src D G κ t γ X) (le : cost.Fits G κ) :
    Metered src D t cost γ X := by
  obtain ⟨C,w,K,run⟩ := c
  refine ⟨C,w,K,?_⟩
  filter_upwards [run] with N clock
  intro e he fit
  obtain ⟨p,r⟩ := clock e he fit
  constructor
  · intro i j hi hj sm
    obtain ⟨L,a,b,c⟩ := p i j hi hj sm
    exact ⟨L,a,b,c.actual.1,c.actual.2.debit le⟩
  · intro U inst l v pos small
    obtain ⟨L,a,b,c⟩ := r U l v pos small
    exact ⟨L,a,b,c.actual.1,c.actual.2.debit le⟩

end Last
end ThinMatmul.WordRAM
