import RankTape
/-! Rank and work of the issued tape, including its final reorientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM
open Real Cascade Filter BudgetTransfer Aspect.Mesh
universe u v w
variable {δ ε ρ x : ℝ} {a b c m k : ℕ}

theorem issued_source (hd : 0 < δ) (hs : δ ≤ 1/2) :
    ∃ (k : ℕ) (R K : ℝ), 1 ≤ R ∧ 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ (s : IntegerSource) (Y : ℝ),
        ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → ∀ ρ x : ℝ,
          δ ≤ ρ → ρ ≤ 1-δ → 0 ≤ x → Y ≤ x →
          2*(1-ρ)*x = lg a → 2*ρ*x = lg c → lg b ≤ (κ ρ-ε)*x →
          let C := (2:ℝ)^(R*penalty ε)
          ∃ z, s.ranked a b c = some z ∧ s.total z ≤ (a*c+2)^k ∧
            s.writeRanked a b c = some z.middle.run.tape ∧
            Tape.read z.middle.run.tape = some (machine z.middle.run.P) ∧
            let P := z.middle.run.P
            P.Correct ∧ Works.{u,v,w} P ∧ (P.work:ℝ) ≤ a*c*C ∧
              (P.products:ℝ) ≤ a*c*(1+4*C*(2:ℝ)^(-(ε^3/K*x))) := by
  obtain ⟨k,R,K,r,g,all⟩ := paired_gap hd hs
  refine ⟨k+36,R,K,r,g,?_⟩
  intro ε he hu
  obtain ⟨s,Y,ready,bound⟩ := all ε he hu
  refine ⟨s.parameters,max Y (lg (1+2*s.rate)),?_⟩
  intro a b c ha hb hc ρ x lo hi hx big e f fit
  obtain ⟨z,hit,ok,fee,rank⟩ := (ready a b c ha hb hc ρ x lo hi hx (le_trans (le_max_left ..) big) e f fit).2
  obtain ⟨valid,count,total⟩ := z.counts ok
  have scale : 1+2*s.rate ≤ a*c := by
    have upper : lg (1+2*s.rate) ≤ lg a + lg c := by
      have l := (le_max_right Y _).trans big
      nlinarith
    have goal := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) upper
    rw [Real.rpow_add (by norm_num : (0:ℝ)<2),recover ha,recover hc,recover (by omega)] at goal
    exact_mod_cast goal
  have written := IntegerSource.restore (s:=s.parameters) (z:=z) (by rwa [s.ranked_eq])
  refine ⟨z,by rwa [s.ranked_eq],IntegerSource.paid ha hb hc scale ok (by rwa [s.searchFee_eq]),
    written.1,written.2.1,valid,works valid,?_,?_⟩
  · have upper := (Nat.cast_le (α:=ℝ)).mpr total
    rw [Nat.cast_mul,Nat.cast_mul,mul_comm] at upper
    exact upper.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  · rw [count]
    refine rank.trans ?_
    have more : (s.rate:ℝ) ≤ (2:ℝ)^(R*penalty ε) :=
      le_trans (Nat.cast_le.mpr (by omega : s.rate ≤ 1+2*s.rate)) bound
    gcongr

theorem issued_thin :
    ∃ (k : ℕ) (R K : ℝ), 1 ≤ R ∧ 1 ≤ K ∧ ∀ β : ℝ, 0 ≤ β → β < 1/2 →
      ∃ s : IntegerSource, ∀ᶠ N : ℕ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (N:ℝ)^β →
        let ε := 1/2-β
        let C := (2:ℝ)^(R*penalty ε)
        ∃ z, s.ranked N b N = some z ∧ s.total z ≤ (N^2+2)^k ∧
          s.writeRanked N b N = some z.middle.run.tape ∧
          Tape.read z.middle.run.tape = some (machine z.middle.run.P) ∧
          let P := z.middle.run.P
          P.Correct ∧ Works.{u,v,w} P ∧ (P.work:ℝ) ≤ (N:ℝ)^2*C ∧
            (P.products:ℝ) ≤ (N:ℝ)^2*(1+4*C*(N:ℝ)^(-(ε^3/K))) := by
  obtain ⟨k,R,K,r,g,all⟩ := issued_source.{u,v,w} (δ:=1/2) (by norm_num) le_rfl
  refine ⟨k,R,K,r,g,?_⟩
  intro β lo hi
  let ε := 1/2-β
  obtain ⟨s,Y,ready⟩ := all ε (sub_pos.mpr hi) (by unfold ε; linarith)
  refine ⟨s,?_⟩
  filter_upwards [eventually_ge_atTop (⌈(2:ℝ)^Y⌉₊+1)] with N hn
  intro b hb width
  have hp : 0 < N := by omega
  have big : Y ≤ lg N := (le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega)))
  have x := lg_nonneg hp
  have fit : lg b ≤ (κ (1/2)-ε)*lg N := by
    have e : κ (1/2) - ε = β := by unfold κ ε;ring
    rw [e,mul_comm β,← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ) < 2),
      recover hb, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),recover hp]
    exact width
  have z := ready N b N hp hb hp (1/2) (lg N) le_rfl (by norm_num) x big
    (by ring) (by ring) fit
  have discount : (2:ℝ)^(-(ε^3/K*lg N)) = (N:ℝ)^(-(ε^3/K)) := by
    rw [mul_comm (ε^3/K),← mul_neg,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),recover hp]
  dsimp only at z ⊢
  rw [discount] at z
  simpa only [sq] using z

end ThinMatmul.WordRAM

