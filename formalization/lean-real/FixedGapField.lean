import FixedGapWidth

/-! The generated-source bound with one word length and one exponent
constant for the entire range of positive gaps. The time includes
reduction-table preparation for the supplied monic relation. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1400000
namespace ThinMatmul.WordRAM
open Real Filter Cascade
open PackedRam (width lanes lanes_pos blocks)
variable {A B X : ℝ}

theorem generated_field (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R : ℝ) (C w : ℕ), 0 < t ∧ 0 ≤ R ∧ 4 ≤ w ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
      ∃ (src : IntegerSource) (D : ℕ), ∀ᶠ N : ℕ in atTop, ∀ e : ℕ,
        0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
        let d := ⌈(N:ℝ)^A⌉₊
        let f := ⌈(N:ℝ)^B⌉₊
        let h := measured N f
        ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
          let gen := src.plans.backend
          ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
            (L:ℝ) ≤ (2:ℝ)^(R*penalty ε)*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
              ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
                src.Billed D t d f u (u.time h t r (r*width p) d e f + Monic.prepare r) L := by
  obtain ⟨j,R,hR,supply⟩ := graded_orders ha hb sum
  let t := 2*(j+0+4)
  have ht : 0 < t := by unfold t;omega
  let C := ⌈2*X*windowRatio B⌉₊
  obtain ⟨P,hP,price⟩ := ((FixedGap.factory hR t C).field C).time (4*windowRatio B)
  let w := FixedGap.words A B C
  refine ⟨t,P,C,w,ht,hP,FixedGap.four ..,?_⟩
  intro ε he small
  obtain ⟨src,D,_,size,all⟩ := supply t (3^j*2^0) ht ε he small
  let J := factoryRate t C D 1
  let U := Monic.rateField C J
  refine ⟨src.parameters,D,?_⟩
  filter_upwards [all,log_steps ha ht,eventually_gt_atTop (U*C+1024)] with N now logs big
  intro e ep le d f h p r hp hr bound gen
  obtain ⟨o,serve⟩ := now e ep le
  have win := o.win
  have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
    have : 0 < p := by omega
    positivity
  have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
    (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
  have room := FixedGap.address win ha.le hb.le le_rfl le_rfl (block_price win.hh fit U d f) big C
  have len := Monic.digits_bits hp r
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
  have use := (serve (lanes h (lengthBits 0 (Monic.digits hp r)))
    (lanes_pos ..) (small_groups win.hh _)).1
  have built := o.produce (Monic.digits_valid hp r) pos (len.le.trans fit) room.room use
  rw [len] at built
  have run := to_polynomial hp hr win.hh win.budget win.long fit built
  refine ⟨_,room,(Monic.rate_log hp hr win.hh win.budget win.hl win.hn C J).trans ?_,run,?_⟩
  · have rp := ratio_pos hb
    have logN := logb_pos (by norm_num : (1:ℝ)<2) win.hn
    have logQ := logb_nonneg (by norm_num : (1:ℝ)<2)
      ((Nat.one_le_cast).mpr (show 1 ≤ p^r from Nat.one_le_pow _ _ (by omega)))
    have fee : U ≤ Monic.rateField C (factoryRate t C (FixedGap.upper R ε) 1) :=
      Nat.add_le_add_right (FixedGap.factory_mono size t C) _
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr fee) (by positivity))
      (price ε he (FixedGap.small sum small))
  obtain ⟨u,hit,_,_,deadline⟩ := run.1
  refine ⟨u,hit,src.invoice le_rfl o logs serve hit ?_⟩
  intro z hz
  rw [← add_assoc]
  exact deadline z hz

end ThinMatmul.WordRAM
