import FixedGapWidth

/-! The generated program and its exact tape, charged for every ring
given by additive digits and the products of the additive generators. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1400000
namespace ThinMatmul.WordRAM
open Real Filter Cascade
open PackedRam (width lanes lanes_pos blocks)
variable {A B X : ℝ}

theorem generated_ring (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R : ℝ) (C w : ℕ), 0 < t ∧ 0 ≤ R ∧ 4 ≤ w ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
      ∃ (src : IntegerSource) (D : ℕ), ∀ᶠ N : ℕ in atTop, ∀ e : ℕ,
        0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
        let d := ⌈(N:ℝ)^A⌉₊
        let f := ⌈(N:ℝ)^B⌉₊
        let h := measured N f
        ∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
          let gen := src.plans.backend
          ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
            (L:ℝ) ≤ (2:ℝ)^(R*penalty ε)*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
            Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
              ∃ u, build gen.issue valid (2^(w*h)) h C D t d e f = some u ∧
                src.Billed D t d f u (u.time h t l.length (lengthBits 0 l) d e f) L := by
  obtain ⟨j,R,hR,supply⟩ := graded_orders ha hb sum
  let t := 2*(j+0+4)
  have ht : 0 < t := by unfold t;omega
  let C := ⌈2*X*windowRatio B⌉₊
  obtain ⟨P,hP,price⟩ := (FixedGap.factory hR t C).time (4*windowRatio B)
  let w := FixedGap.words A B C
  refine ⟨t,P,C,w,ht,hP,FixedGap.four ..,?_⟩
  intro ε he small
  obtain ⟨src,D,_,size,all⟩ := supply t (3^j*2^0) ht ε he small
  let J := factoryRate t C D 1
  refine ⟨src.parameters,D,?_⟩
  filter_upwards [all,log_steps ha ht,eventually_gt_atTop (J*C+1024)] with N now logs big
  intro e ep le d f h U inst l valid hs bound gen
  obtain ⟨o,serve⟩ := now e ep le
  have win := o.win
  have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
  have fit := bit_capacity win.hn win.hl (volume_log l).2 vol X hx bound
  have room := FixedGap.address win ha.le hb.le le_rfl le_rfl (block_price win.hh fit J d f) big C
  have pos := logb_nonneg (by norm_num : (1:ℝ)<2)
    ((Nat.one_le_cast).mpr (volume_bounds l).1)
  have use := (serve (lanes h (lengthBits 0 l)) (lanes_pos ..) (small_groups win.hh _)).1
  have run := o.produce valid hs fit room.room use
  refine ⟨_,room,(time_log win.hh win.budget win.hl win.hn hs (volume_log l).2 J).trans ?_,run,?_⟩
  · have rp := ratio_pos hb
    have logN := logb_pos (by norm_num : (1:ℝ)<2) win.hn
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le (α:=ℝ) |>.mpr (FixedGap.factory_mono size t C)) (by positivity))
      (price ε he (FixedGap.small sum small))
  obtain ⟨u,hit,_,_,deadline⟩ := run.1
  exact ⟨u,hit,src.invoice le_rfl o logs serve hit deadline⟩

end ThinMatmul.WordRAM
