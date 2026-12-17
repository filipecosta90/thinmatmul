import RamCapacity
import RamThinShapes

/-! The real-exponent shapes of Appendix K. In each statement the
returned numeric root program can be recovered by finite search.
The clock includes a separate setup charge z for every z within the
stated polynomial allowance. No claim that the exhaustive search itself
fits this allowance is made. All multiplication-table, arithmetic and
I/O costs in the clock are uniform in the supplied multiplication law. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width blocks)
noncomputable section
variable {A B γ X : ℝ} {t : ℕ}


theorem ring_deadline (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C m : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := cut B N
    ∀ (U : Type) [AddCommGroup U], ∀ l : List (Digit U),
      Valid l → 0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
      ∃ a b c k : ℕ, ∃ F : Program,
        generate a b c (D*(a*c)) = some F ∧
        Space N (windowRatio B) C h d f k m ∧
        (k:ℝ) ≤ K*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
        ∀ z ≤ Z*(a*c)^t, Amplified l F C h a b c t d e f z k := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := eventual_thin ha hb hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio B⌉₊
  let D := factorCost R (ε/4)
  let L := rootRate t C D Z*4
  refine ⟨D,C,wordScale (windowRatio B) A B C (L*C),4*windowRatio B*L,?_⟩
  filter_upwards [grow] with N now
  intro e he le d f h U inst l valid hs bound
  obtain ⟨hd,hf,_,_,w,y,s⟩ := now e he le
  have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
  have fit := bit_capacity w.hn w.hl (volume_log l).2 vol X hx bound
  obtain ⟨a,b,c,F,hit,runs⟩ := supply.packed s hd he hf w.hh w.budget w.long hs fit valid Z
  refine ⟨a,b,c,L*blocks (d*f*lengthBits 0 l) h,F,hit,?_,?_,runs⟩
  · exact address_bound w ha.le hb.le le_rfl le_rfl (block_price w.hh fit L d f) C
  exact time_log w.hh w.budget w.hl w.hn hs (volume_log l).2 L

theorem monic_deadline (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C m : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := cut B N
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      ∃ a b c k : ℕ, ∃ F : Program,
        generate a b c (D*(a*c)) = some F ∧
        Space N (windowRatio B) C h d f k m ∧
        (k:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        ∀ z ≤ Z*(a*c)^t, Monic.Runs hp r F C h a b c t d e f z k := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := eventual_thin ha hb hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio B⌉₊
  let D := factorCost R (ε/4)
  let L := rootRate t C D Z*4
  let U := Monic.rateField C L
  refine ⟨D,C,wordScale (windowRatio B) A B C (U*C),4*windowRatio B*U,?_⟩
  filter_upwards [grow] with N now
  intro e he le d f h p r hp hr bound
  obtain ⟨hd,hf,_,_,w,y,s⟩ := now e he le
  have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
    have : 0 < p := by omega
    positivity
  have fit : r*width p ≤ C*h := bit_capacity w.hn w.hl
    (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
  have len := Monic.digits_bits hp r
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [len]; exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
  obtain ⟨a,b,c,F,hit,runs⟩ := supply.packed s hd he hf w.hh w.budget w.long pos
    (len.le.trans fit) (Monic.digits_valid hp r) Z
  rw [len] at runs
  exact ⟨a,b,c,U*blocks (d*f*(r*width p)) h,F,hit,
    address_bound w ha.le hb.le le_rfl le_rfl (block_price w.hh fit U d f) C,
    Monic.rate_log hp hr w.hh w.budget w.hl w.hn C L,
    fun z hz => Monic.specialize hp hr w.hh w.budget w.long fit (runs z hz)⟩

theorem signed_deadline (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ D C m K : ℕ,
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := cut B N
    ∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
      ∃ a b c : ℕ, ∃ F : Program,
        generate a b c (D*(a*c)) = some F ∧
        Space N (windowRatio B) C h d f (K*(d*f)) m ∧
        ∀ z ≤ Z*(a*c)^t, Signed.Exact F C h H a b c t d e f z (K*(d*f)) := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := eventual_thin ha hb hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := 3*(expBits (windowRatio B) γ + expBits (windowRatio B) X)+2
  let D := factorCost R (ε/4)
  let K := rootRate t C D Z*4*C+96
  refine ⟨D,C,wordScale (windowRatio B) A B C K,K,?_⟩
  filter_upwards [grow] with N now
  intro e he le d f h H bound
  obtain ⟨hd,hf,ed,ef,w,y,s⟩ := now e he le
  obtain ⟨limit,fit⟩ := input_capacity w.hn w.hl hg hx le bound
  obtain ⟨a,b,c,F,hit,runs⟩ := supply.signed s hd he hf w.hh w.budget w.long
    limit fit ed ef Z
  exact ⟨a,b,c,F,hit,address_bound w ha.le hb.le le_rfl le_rfl le_rfl C,runs⟩

end
end ThinMatmul.WordRAM
