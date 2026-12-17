import RamLastFactory
/-! Complete integer sizing and packed execution for the corollary
with the small dimension last. -/
namespace ThinMatmul.WordRAM
open Real Filter Straight
open PackedRam (width lanes lanes_pos blocks)
variable {γ X : ℝ} {t : ℕ}

def Parameters.lastField (u : Parameters) (src : Designer) (n m p r : ℕ) :=
  Last.polynomial src p r (u.capacity n n) (measured n n) u.C u.D u.power n m

def Parameters.lastRing {U : Type} [AddCommGroup U] {l : List (Digit U)}
    (u : Parameters) (src : Designer) (valid : Valid l) (n m : ℕ) :=
  Last.contractBy src valid (u.capacity n n) (measured n n) u.C u.D u.power n m

namespace Last

theorem generated_times (hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X)
    (ht : 0 < t) (Z : ℕ) :
    ∃ (D C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := measured n n
    ∀ src : Designer, Complete src →
      (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
        ∃ k : ℕ, Space n (windowRatio 1) C h n n k w ∧
          (k:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
          UsingPolynomial src hp r (2^(w*h)) h C D t n m Z k) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
        ∃ k : ℕ, Space n (windowRatio 1) C h n n k w ∧
          (k:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume l)/logb 2 n) ∧
          Made src valid (2^(w*h)) h C D t n m Z k) := by
  obtain ⟨δ,ρ,ε,hδ,small,grow⟩ := eventual_measured (A:=1) (B:=1)
    (by norm_num) (by norm_num) hg (by norm_num;exact gap) ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio 1⌉₊
  let D := 1 + 3*factorCost R (ε/4)
  let L := price t C D Z
  let U := Monic.rateField C L
  let w := wordScale (windowRatio 1) 1 1 C (U*C)
  refine ⟨D,C,w,4*windowRatio 1*U,?_⟩
  filter_upwards [grow] with n now
  intro m hm le h src certified
  have e := now m hm le
  simp only [Real.rpow_one,Nat.ceil_natCast,one_mul,one_add_one_eq_two] at e
  obtain ⟨hn,_,_,_,win,y,shape⟩ := e
  have few := charge win gap hm le
  have self : n ≤ ⌈(n:ℝ)^(1:ℝ)⌉₊ := by simp
  constructor
  · intro p r hp hr bound
    have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
      have : 0 < p := by omega
      positivity
    have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
      (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
    have room := address_bound win zero_le_one zero_le_one self self
      (block_price win.hh fit U n n) C
    have len := Monic.digits_bits hp r
    have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
      rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have built := generate_last supply shape certified hn hm win.hh win.budget win.long few
      pos (len.le.trans fit) (Monic.digits_valid hp r) room.room Z
    rw [len] at built
    exact ⟨_,room,Monic.rate_log hp hr win.hh win.budget win.hl win.hn C L,
      as_polynomial hp hr win.hh win.budget win.long fit built⟩
  · intro V inst l valid hs bound
    have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
    have fit := bit_capacity win.hn win.hl (volume_log l).2 vol X hx bound
    have room := address_bound win zero_le_one zero_le_one self self
      (block_price win.hh fit U n n) C
    obtain ⟨⟨kit,hit,ok,fast,cost⟩,correct⟩ :=
      generate_last supply shape certified hn hm win.hh win.budget win.long few
        hs fit valid room.room Z
    refine ⟨_,room,time_log win.hh win.budget win.hl win.hn hs (volume_log l).2 U,?_,correct⟩
    exact ⟨kit,hit,ok,fast,fun z hz =>
      (cost z hz).trans (Nat.mul_le_mul_right _ (Nat.le_add_right L _))⟩

end Last
end ThinMatmul.WordRAM
