import FixedGapWidth

/-! The exact integer algorithm with a generated and paid source. We choose a
dyadic modulus from the actual integer shape, so each residue occupies
one lane and the resulting product lifts uniquely by centering. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1400000
namespace ThinMatmul.WordRAM
open Real Filter Cascade
open PackedRam (width)
variable {A B X : ℝ}

theorem generated_signed (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R : ℝ) (C w : ℕ), 0 < t ∧ 0 ≤ R ∧ 4 ≤ w ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
      ∃ (src : IntegerSource) (D K : ℕ), (K:ℝ) ≤ (2:ℝ)^(R*penalty ε) ∧
        ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
        let d := ⌈(N:ℝ)^A⌉₊
        let f := ⌈(N:ℝ)^B⌉₊
        let h := measured N f
        let L := K*(d*f)
        ∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
          let gen := src.plans.backend
          Space N (windowRatio B) C h d f L w ∧
          Signed.IntegerRun gen.issue (2^(w*h)) h C D H t d e f 1 L ∧
            ∃ u, build gen.issue (Monic.data_valid (Signed.legal h e H))
                (2^(w*h)) h C D t d e f = some u ∧
              src.Billed D t d f u (u.time h t 1 (width (Signed.modulus h e H)) d e f +
                32*(d*e+e*f+d*f)) L := by
  obtain ⟨j,R,hR,supply⟩ := graded_orders ha hb sum
  let t := 2*(j+0+4)
  have ht : 0 < t := by unfold t;omega
  let C := 3*(expBits (windowRatio B) 1 + expBits (windowRatio B) X)+2
  obtain ⟨P,hP,price⟩ := ((FixedGap.factory hR t C).mul
    (Gap.Controlled.fixed C)).add (Gap.Controlled.fixed 96)
  let w := FixedGap.words A B C
  refine ⟨t,P,C,w,ht,hP,FixedGap.four ..,?_⟩
  intro ε he small
  obtain ⟨src,D,_,size,all⟩ := supply t (3^j*2^0) ht ε he small
  let K := factoryRate t C D 1 * C + 96
  refine ⟨src.parameters,D,K,?_,?_⟩
  · exact le_trans (Nat.cast_le (α:=ℝ) |>.mpr
      (Nat.add_le_add_right (Nat.mul_le_mul_right C (FixedGap.factory_mono size t C)) 96))
      (price ε he (FixedGap.small sum small))
  filter_upwards [all,log_steps ha ht,eventually_gt_atTop (K+1024)] with N now logs big
  intro e ep le d f h L H bound gen
  obtain ⟨o,serve⟩ := now e ep le
  have win := o.win
  have mid : (e:ℝ) ≤ (N:ℝ)^(1:ℝ) :=
    le.trans (rpow_le_rpow_of_exponent_le win.hn.le (by nlinarith [sq_nonneg (A-B)]))
  obtain ⟨m₁,m₂⟩ := input_capacity win.hn win.hl zero_le_one hx mid bound
  have room := FixedGap.address win ha.le hb.le le_rfl le_rfl (le_refl (K*(d*f))) big C
  have fit : width (Signed.modulus h e H) ≤ C*h := Signed.bits_fit win.hh m₁ m₂
  have len := Signed.data_bits h e H
  have pos : 0 < lengthBits 0 (Monic.data (Signed.legal h e H)) := by
    rw [len];unfold PackedRam.width;omega
  have use := (serve _ (by decide : 0 < 1) win.hh).1
  rw [← Signed.one_lane h e H] at use
  have built := o.produce (Monic.data_valid (Signed.legal h e H)) pos
    (len.le.trans fit) room.room use
  rw [len] at built
  have run := Signed.to_integer win.hh o.short o.small fit built
  refine ⟨room,run,?_⟩
  obtain ⟨u,hit,_,_,deadline⟩ := run.1
  refine ⟨u,hit,src.invoice le_rfl o logs serve hit ?_⟩
  intro z hz
  rw [← add_assoc]
  exact deadline z hz

end ThinMatmul.WordRAM
