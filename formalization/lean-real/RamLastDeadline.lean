import RamLastShape

/-! Packed input corollary for N × N by N × m. The principal memory
bound is the packed first input size. Both input and output formats
are the same contiguous formats as for a thin contraction index. -/
namespace ThinMatmul.WordRAM
open Real Filter Straight
open PackedRam (width lanes lanes_pos blocks)
noncomputable section
namespace Last
variable {γ X : ℝ} {n m t h C a b c r p z L : ℕ}

def FieldRun (hp : 2 ≤ p) (r : ℕ) (F : Program) (C h a b c t n m z k : ℕ) : Prop :=
  let g := lanes h (r*width p)
  F.Fits a c b ∧ ∀ W, capacity h C ≤ W → ∃ u : Chip (2*C),
    u.Small h ∧ z + clock F u h g r a b c t n m + Monic.prepare r ≤ k ∧
    Monic.evaluates hp r n n m g (productPlan F u W h g r (r*width p) a b c t n n m)

theorem as_field {F : Program} (hp : 2 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (budget : 2^(16*h) ≤ n*n) (long : h ≤ n)
    (fit : r*width p ≤ C*h)
    (alg : Runs (Monic.digits hp r) F C h a b c t n m z
      (L*blocks (n*n*(r*width p)) h)) :
    FieldRun hp r F C h a b c t n m z
      (Monic.rateField C L*blocks (n*n*(r*width p)) h) := by
  obtain ⟨ok,all⟩ := alg
  refine ⟨ok,fun W big => ?_⟩
  obtain ⟨u,fast,time,ans⟩ := all W big
  rw [Monic.digits_len,Monic.digits_bits] at time ans
  refine ⟨u,fast,?_,?_⟩
  · have z₀ : 0 < r*width p := Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have q := PackedRam.total_groups n hh z₀ fit (long.trans (Nat.le_mul_of_pos_right n z₀))
    rw [Monic.rateField,add_mul,mul_assoc (128*_)]
    exact Nat.add_le_add time ((Monic.prepare_bound hh budget fit).trans (Nat.mul_le_mul_left _ q))
  intro Q _ _ x y
  exact ⟨_,ans (Monic.arithmetic hp r Q) x y,fun φ θ root i => Monic.field_result hp φ θ Q root x y i⟩

theorem ring_deadline (hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := cut 1 n
    ∀ (U : Type) [AddCommGroup U], ∀ l : List (Digit U),
      Valid l → 0 < lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
      ∃ a b c k : ℕ, ∃ F : Program,
        generate a c b (D*(a*c)) = some F ∧
        Space n (windowRatio 1) C h n n k w ∧
        (k:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume l)/logb 2 n) ∧
        ∀ z ≤ Z*(a*c)^t, Runs l F C h a b c t n m z k := by
  obtain ⟨δ,ρ,ε,hδ,small,grow⟩ := shapes hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio 1⌉₊
  let D := 1 + 3*factorCost R (ε/4)
  let L := rateLast t C D Z
  refine ⟨D,C,wordScale (windowRatio 1) 1 1 C (L*C),4*windowRatio 1*L,?_⟩
  filter_upwards [grow] with n now
  intro m hm le h U inst l valid hs bound
  obtain ⟨hn,w,few,y,s⟩ := now m hm le
  have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
  have fit := bit_capacity w.hn w.hl (volume_log l).2 vol X hx bound
  obtain ⟨a,b,c,F,hit,runs⟩ := issued supply s hn hm w.hh w.budget w.long few hs fit valid Z
  have self : n ≤ ⌈(n:ℝ)^(1:ℝ)⌉₊ := by simp
  exact ⟨a,b,c,L*blocks (n*n*lengthBits 0 l) h,F,hit,
    address_bound w zero_le_one zero_le_one self self (block_price w.hh fit L n n) C,
    time_log w.hh w.budget w.hl w.hn hs (volume_log l).2 L,runs⟩

theorem monic_deadline (hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := cut 1 n
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
      ∃ a b c k : ℕ, ∃ F : Program,
        generate a c b (D*(a*c)) = some F ∧
        Space n (windowRatio 1) C h n n k w ∧
        (k:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
        ∀ z ≤ Z*(a*c)^t, FieldRun hp r F C h a b c t n m z k := by
  obtain ⟨δ,ρ,ε,hδ,small,grow⟩ := shapes hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio 1⌉₊
  let D := 1 + 3*factorCost R (ε/4)
  let L := rateLast t C D Z
  let U := Monic.rateField C L
  refine ⟨D,C,wordScale (windowRatio 1) 1 1 C (U*C),4*windowRatio 1*U,?_⟩
  filter_upwards [grow] with n now
  intro m hm le h p r hp hr bound
  obtain ⟨hn,w,few,y,s⟩ := now m hm le
  have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
    have : 0 < p := by omega
    positivity
  have fit : r*width p ≤ C*h := bit_capacity w.hn w.hl
    (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
  have len := Monic.digits_bits hp r
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [len]; exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
  obtain ⟨a,b,c,F,hit,runs⟩ := issued supply s hn hm w.hh w.budget w.long few pos
    (len.le.trans fit) (Monic.digits_valid hp r) Z
  rw [len] at runs
  have self : n ≤ ⌈(n:ℝ)^(1:ℝ)⌉₊ := by simp
  exact ⟨a,b,c,U*blocks (n*n*(r*width p)) h,F,hit,
    address_bound w zero_le_one zero_le_one self self (block_price w.hh fit U n n) C,
    Monic.rate_log hp hr w.hh w.budget w.hl w.hn C L,
    fun z hz => as_field hp hr w.hh w.budget w.long fit (runs z hz)⟩

end Last
end
end ThinMatmul.WordRAM
