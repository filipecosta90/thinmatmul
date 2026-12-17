import UniformGapFit
import UniformGapSource

/-! One set of integer constants per gap serves all requests above the
stated transition, with absolute size cutoff and degree chosen first. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5600
namespace ThinMatmul.WordRAM.FixedGap
open Real Filter Cascade
variable {A B : ℝ}

theorem ready (ha : 0 < A) (hb : 0 < B) (sum : A+B=2) :
    ∃ (j : ℕ) (R : ℝ), 1 ≤ R ∧ ∀ C : ℕ, ∃ U : ℝ, 1 ≤ U ∧ ∃ N₀ : ℕ,
    ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 → ∃ (src : Graded) (D : ℕ), 0 < D ∧
      (D:ℝ) ≤ (2:ℝ)^(R * penalty (ε/4)) ∧
      ∀ N : ℕ, N₀ ≤ N → U*penalty ε/ε ≤ logb 2 N →
      let d := ⌈(N:ℝ)^A⌉₊
      let f := ⌈(N:ℝ)^B⌉₊
      let t := 2*(j+0+4)
      let J := factoryRate t C D 1
      ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*root d t ∧
      (Monic.rateField C J*C+1024 < N ∧ J*C+96+1024 < N) ∧
      ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
        Orders A B (A*B/2-ε) d e f (measured N f) t N D (3^j*2^0) ∧
        ∀ g, 0 < g → g ≤ measured N f → src.Active j (request d e f g t D) := by
  let ρ := B/(A+B)
  let δ := min ρ (1-ρ)
  have hd : 0 < δ := by
    have hp : ρ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    exact lt_min (by unfold ρ;positivity) (by linarith)
  have hs : δ ≤ 1/2 := by unfold δ; linarith [min_le_left ρ (1-ρ),min_le_right ρ (1-ρ)]
  obtain ⟨j,R,V,hR,hV,src⟩ := source (show 0 < δ/4 by positivity) (by linarith)
  let t := 2*(j+0+4)
  let G := 3^j*2^0
  have ht : 0 < t := by unfold t;omega
  obtain ⟨N₀,steady⟩ := stable ha hb ht
  refine ⟨j,R,hR,?_⟩
  intro C
  obtain ⟨P,hP,price⟩ := room_price hR t C G
  refine ⟨margin A V P t,le_max_left ..,N₀,?_⟩
  intro ε he fit
  have eu := small sum fit
  obtain ⟨s,Y,y,supply,size⟩ := src (ε/4) (by positivity) (by linarith)
  let D := 1+2*s.rate
  refine ⟨s,D,by unfold D;omega,size,?_⟩
  intro N hn limit d f t' J
  have st := steady N hn
  obtain ⟨win,units,paid,start⟩ := compare ha hV hP ht st.large he eu limit
  obtain ⟨p₀,p₁⟩ := room_bound price he eu size
  have bill : Named.price D G ≤ root d t := by
    have ok := (root_ok (lg_ceiling st.large ha ht).1 ht).1
    have pos : 0 < root d t := by
      by_contra! h
      have r : root d t = 0 := by omega
      have v : d ≤ (root d t)^t := ok
      rw [r,zero_pow ht.ne'] at v
      exact (not_le_of_gt (lg_ceiling st.large ha ht).1) v
    apply (Nat.cast_le (α:=ℝ)).mp
    exact p₀.trans ((rpow_le_rpow_of_exponent_le (by norm_num) paid).trans_eq (recover pos))
  have ready : requiredRoom t C D ≤ N := by
    exact (Nat.cast_le (α:=ℝ)).mp (p₁.trans
      ((rpow_le_rpow_of_exponent_le (by norm_num) units).trans_eq (recover (by have := st.large;omega))))
  have big : Monic.rateField C J*C + 96 + 1025 ≤ N := ready
  have le : J*C ≤ Monic.rateField C J*C := Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  exact ⟨st.logarithm,⟨by omega,by omega⟩,
    fun e ep el => install ha hb sum ht he fit st win
      ((mul_le_mul_of_nonneg_left y (by norm_num)).trans start) s supply bill ep el⟩

end ThinMatmul.WordRAM.FixedGap
