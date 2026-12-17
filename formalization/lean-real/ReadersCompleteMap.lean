import ReadersCompleteSeed

/-! The same choice of dimensions works for every excluded prime.
Taking the requested integer to be 1 gives the version without an
exclusion. Each formula is evaluated after clearing its denominators. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option exponentiation.threshold 1200
set_option maxHeartbeats 1900000
namespace ThinMatmul.BudgetTransfer
open IntegralAlgebra IntegralLayers
open ShortListScale GroupedCopies GroupedRect.Combine StoppedList
open SmoothOrders SingleRun
open RunLoans (final)
noncomputable section
variable {n d I x y k L C m r u : ℕ}

def MapAt (n d I x y k C : ℕ) : Prop :=
  ∀ p : ℕ, p = 1 ∨ p.Prime → ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧
    m ≤ 2^commonBits n ∧ Fourier.rank (orders m) ≤ m ∧
    (∀ q : ℕ, q.Prime → q ∣ m → q ≤ n^26+2) ∧
    ∃ f : Seed n d I x y k C m,
      total f.X f.Y f.Z ≤ n^1004 ∧
      ∀ (i : Input I x y) (j : Input I y k) (o : Input I x k),
        PowerDigits.single f.layout (cleared f.X) f.key f.slot f.right f.output i j o =
          (tower m).D.embed (((m^total f.X f.Y f.Z:ℕ):ℤ)*(Target I x y k).coeff i j o)

theorem reserved_choice {ι : Type} [Fintype ι] {ℓ : ι → ℕ} {H : ℕ}
    (p : ℕ) (hp : p = 1 ∨ p.Prime) (m : choices n → ℕ) (w : choices n → ι → ℕ)
    (R : ∀ j, Reserved n H ℓ j.val (m j) (w j)) :
    ∃ j : choices n, p.Coprime (m j) := by
  let two : choices n := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  rcases hp with rfl | hp
  · exact ⟨two,Nat.coprime_one_left _⟩
  by_cases h : p ≤ n^26+2
  · let j : choices n := ⟨p,Nat.mem_primesLE.mpr ⟨h,hp⟩⟩
    exact ⟨j,(R j).2.1⟩
  · exact ⟨two,hp.coprime_iff_not_dvd.mpr (fun e => h ((R two).2.2.2.2.2.1 p hp e))⟩

open ThinMatmul.LiveChart ChainRows.Prefix.Machine
open PackedBranch PackedBranch.Parallel
open scoped Classical

theorem routed_map {z : Adaptive} {hn : 513 ≤ n}
    (hk : 184921 ≤ L) (hc : 2*(7*L+10267+2) ≤ C) (large : 2*(36*1001+120100)+8 ≤ C/2)
    (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (paid : RunLoans.CoreResult L (Adaptive.traces hn d z))
    (fit : final L (Adaptive.traces hn d z) 0 ≤ final L (Adaptive.traces hn d z) 1)
    (cap : Packed.space L n d ≤ RunLoans.finalArea L (Adaptive.traces hn d z) * 2^(20002*Φ n)) :
    let a := Adaptive.traces hn d z
    MapAt n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) C := by
  have constant : 20002 ≤ C := le_trans (by decide : 20002 ≤ 2*(0+10267+2))
    ((Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.zero_le (7*L)) _) _)).trans hc)
  intro a p hp
  have depth : n*Population.r n*Population.ell n ≤ d := by rw [Nat.mul_assoc];exact hd
  obtain ⟨v,good⟩ := LiveCap.live_path hn depth hu z
  let b : Packed L a false := ⟨v,le_trans (by decide : 184801 ≤ 184921) hk,paid,by simp⟩
  obtain ⟨mods,ws,spec,fits,price,_⟩ := three_run_orders a hn (z.hm n) depth hu
  obtain ⟨j,avoid⟩ := reserved_choice p hp mods ws spec
  let R := spec j
  have small := fits j
  let pick : Flow.Crop.Selector (K R.1) := LiveChart.select R.1 n d
  have x : b.Windows R (Flow.Crop.reader pick) := by
    apply LiveCap.timed_windows (z:=z) (hn:=hn) b good R
    intro s bs U W g _ I _ _ hi jobs F G x V q ok u _ mark
    have hp : 0 < ChainRows.quotient n I bs := by
      unfold ChainRows.quotient
      rw [Body.wiresOf,PackedDigit.cross_length,PackedRestriction.tags_length,PackedRestriction.wire_count]
      unfold SingleRun.issued at hi
      exact Nat.pos_of_mul_pos_left hi
    exact active _ hp _ ok (Front.routed Front.crossing R.1 z q u mark)
  have y : b.Companions R small (Flow.Crop.reader pick) 1001 :=
    b.cropped_vectors R small pick le_rfl (LiveChart.bounded R.1 n d)
  obtain ⟨load,pow⟩ := b.window_power R _ small (price j) le_rfl large x y
  obtain ⟨view,e⟩ := load.readers_power ((by decide : 220 ≤ 20002).trans constant) pow
  have draw : Packed.space L n d ≤ actualCopies L a * (final L a 1*final L a 2) * 2^(20002*Φ n) := by
    rw [← Nat.mul_assoc]
    exact cap
  have growth : ((2^(20002*Φ n):ℕ):ℝ) ≤ Real.exp ((C:ℝ)*Φ n) := by
    rw [← Real.log_le_iff_le_exp (by positivity),Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have ln : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have high : (20002:ℝ) ≤ C := by exact_mod_cast constant
    push_cast
    exact (mul_le_of_le_one_right (by positivity) ln).trans (mul_le_mul_of_nonneg_right high (by positivity))
  obtain ⟨f,ef⟩ := b.seed_power R _ hc fit draw (Nat.two_pow_pos _) growth view e
  exact ⟨_,R.1,avoid,small,rank_bound R.1,R.2.2.2.2.2.1,f,ef,f.single⟩

end
end ThinMatmul.BudgetTransfer

