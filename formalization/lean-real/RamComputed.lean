import RamSignedProgram
import RamFallback

/-! Uniform numerical inputs, with one isolated choice of the template
designer. For each fixed exponent regime, only integer constants are
needed. The width is computed from N and the actual last dimension.
The bounds in this module cover execution and an arbitrary extra charge
up to Z times the t-th power of the template output area. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (width blocks)
variable {A B γ X : ℝ} {t : ℕ}

structure Parameters where
  C : ℕ
  D : ℕ
  w : ℕ
  power : ℕ

def Parameters.capacity (u : Parameters) (N f : ℕ) := 2^(u.w * measured N f)

def Parameters.field (u : Parameters) (src : Designer) (N d e f p r : ℕ) :=
  polynomial src p r (u.capacity N f) (measured N f) u.C u.D u.power d e f

def Parameters.signed (u : Parameters) (src : Designer) (N d e f H : ℕ) :=
  Signed.integer src (u.capacity N f) (measured N f) u.C u.D H u.power d e f

def Parameters.ring {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (u : Parameters) (src : Designer) (valid : Valid l) (N d e f : ℕ) :=
  executeBy src valid (u.capacity N f) (measured N f) u.C u.D u.power d e f

noncomputable section

theorem generated_times (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C w C₁ w₁ K₁ : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ src : Designer, Complete src →
      (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ k : ℕ, Space N (windowRatio B) C h d f k w ∧
          (k:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
          PolynomialRun src hp r (2^(w*h)) h C D t d e f Z k) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
        ∃ k : ℕ, Space N (windowRatio B) C h d f k w ∧
          (k:ℝ) ≤ K*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
          Produced src valid (2^(w*h)) h C D t d e f Z k) ∧
      (∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
        Space N (windowRatio B) C₁ h d f (K₁*(d*f)) w₁ ∧
        Signed.IntegerRun src (2^(w₁*h)) h C₁ D H t d e f Z (K₁*(d*f))) := by
  obtain ⟨δ,ρ,ε,hδ,small,grow⟩ := eventual_measured ha hb hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio B⌉₊
  let C₁ := 3*(expBits (windowRatio B) γ + expBits (windowRatio B) X)+2
  let D := factorCost R (ε/4)
  let L := factoryRate t C D Z
  let U := Monic.rateField C L
  let w := wordScale (windowRatio B) A B C (U*C)
  let K₁ := factoryRate t C₁ D Z*C₁ + 96
  let w₁ := wordScale (windowRatio B) A B C₁ K₁
  refine ⟨D,C,w,C₁,w₁,K₁,4*windowRatio B*U,?_⟩
  filter_upwards [grow] with N now
  intro e he le d f h src certified
  obtain ⟨hd,hf,short,short',win,y,shape⟩ := now e he le
  refine ⟨?_,?_,?_⟩
  · intro p r hp hr bound
    have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
      have : 0 < p := by omega
      positivity
    have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
      (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (block_price win.hh fit U d f) C
    have len := Monic.digits_bits hp r
    have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
      rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have built := supply.produce shape certified (Monic.digits_valid hp r) hd he hf win.hh
      win.budget win.long pos (len.le.trans fit) room.room short Z
    rw [len] at built
    exact ⟨_,room,Monic.rate_log hp hr win.hh win.budget win.hl win.hn C L,
      to_polynomial hp hr win.hh win.budget win.long fit built⟩
  · intro V inst l valid hs bound
    have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
    have fit := bit_capacity win.hn win.hl (volume_log l).2 vol X hx bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (block_price win.hh fit U d f) C
    obtain ⟨⟨kit,hit,ok,fast,cost⟩,correct⟩ := supply.produce shape certified valid
      hd he hf win.hh win.budget win.long hs fit room.room short Z
    refine ⟨_,room,time_log win.hh win.budget win.hl win.hn hs (volume_log l).2 U,?_,correct⟩
    exact ⟨kit,hit,ok,fast,fun z hz =>
      (cost z hz).trans (Nat.mul_le_mul_right _ (Nat.le_add_right L _))⟩
  · intro H bound
    obtain ⟨mid,mag⟩ := input_capacity win.hn win.hl hg hx le bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (le_refl (K₁*(d*f))) C₁
    have len := Signed.data_bits h e H
    have fit := Signed.bits_fit win.hh mid mag
    have pos : 0 < lengthBits 0 (Monic.data (Signed.legal h e H)) := by
      rw [len];unfold PackedRam.width;omega
    have built := supply.produce shape certified (Monic.data_valid (Signed.legal h e H))
      hd he hf win.hh win.budget win.long pos (len.le.trans fit) room.room short Z
    rw [len] at built
    exact ⟨room,Signed.to_integer win.hh short short' fit built⟩

end
end ThinMatmul.WordRAM
