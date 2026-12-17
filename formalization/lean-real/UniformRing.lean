import UniformPrice
import UniformGapRing
import UniformShapeProgram

/-! A single starting size for all positive gaps in the packed ring bound.
The comparison with a finite tape is charged in both branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X : ℝ}

def RingJob (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w c : ℕ)
    (src : IntegerSource) (D n e : ℕ) (A B : ℝ)
    {U : Type} [AddCommGroup U] {l : List (Digit U)} (valid : Valid l) (budget : ℝ) :=
  let d := ⌈(n:ℝ)^A⌉₊
  let f := ⌈(n:ℝ)^B⌉₊
  let h := measured n f
  let g := WordRAM.cut 1 n
  let cost := switchFee c n
  let x := logb 2 n
  if choose c n then
    let gen := src.plans.backend
    ∃ L : ℕ, (cost:ℝ) + L ≤ budget ∧ Space n (windowRatio B) C h d f L w ∧
      Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
      ∃ u, build gen.issue valid (2^(w*h)) h C D t d e f = some u ∧
        src.Billed D t d f u (u.time h t l.length (lengthBits 0 l) d e f) L
  else
    let z := Mesh.Transition.amount M n
    let P := Mesh.checking T
    (cost:ℝ) + Mesh.Transition.fullRate J (Mesh.power P T)*z ≤ budget ∧
    x ≤ windowRatio 1 * ((v*g:ℕ):ℝ) ∧ ((v*g:ℕ):ℝ) ≤ v*x ∧
    Mesh.Transition.RingProgram P T J g (2^(v*g)) d e f valid z

theorem ring_log {U : Type} [AddCommGroup U] {l : List (Digit U)} (hs : 0<lengthBits 0 l) :
    1 ≤ logb 2 (volume l:ℝ) := by
  have vol : 2 ≤ volume l := by
    cases l with
    | nil => exact False.elim ((lt_irrefl 0) hs)
    | cons u l =>
      have eq : volume (u::l) = u.m * volume l := by simp [volume]
      rw [eq]
      exact u.large.trans (Nat.le_mul_of_pos_right _ (volume_bounds l).1)
  have p : 0 < (volume l:ℝ) := by exact_mod_cast (volume_bounds l).1
  rw [le_logb_iff_rpow_le (by norm_num) p,Real.rpow_one]
  exact_mod_cast vol

theorem ring (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hx : 0≤X) :
    ∃ (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w : ℕ) (R : ℝ) (N₀ : ℕ),
      Mesh.Measured T ∧ 0≤M ∧ 0<t ∧ 0≤R ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 →
        ∃ (src : IntegerSource) (D c : ℕ), ∀ n : ℕ, N₀≤n → ∀ e : ℕ,
          0<e → (e:ℝ)≤(n:ℝ)^(A*B/2-ε) →
          ∀ (U : Type) [AddCommGroup U] (l : List (Digit U)) (valid : Valid l),
          0<lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
          RingJob T J v M t C w c src D n e A B valid
            (2^(R*penalty ε)*target A B n (logb 2 (volume l))) := by
  obtain ⟨T,ht⟩ := Mesh.billing (C:=150001) (@Mesh.Issued)
  obtain ⟨t,R,U,C,w,pt,hr,hu,_,N₀,later⟩ := uniform_ring ha hb ab hx
  obtain ⟨J,v,M,_,hm,early⟩ := Mesh.Transition.ring_program (Mesh.checking T) T ha hb ab hx
  let k := Mesh.power (Mesh.checking T) T
  let H := (Mesh.Transition.fullRate J k:ℝ)
  obtain ⟨S,_,rate⟩ := transition_rate (U+1) H M (by linarith) (by unfold H;positivity) hm
  have base : 0 ≤ max R S := hr.trans (le_max_left ..)
  obtain ⟨N,run⟩ := eventually_atTop.mp (early.and (switch_bound.and log_ge))
  refine ⟨T,J,v,M,t,C,w,max R S+1,max (max N N₀) 1,ht,hm,pt,by linarith,?_⟩
  intro ε he smallε
  obtain ⟨src,D,long⟩ := later ε he smallε
  let c := cut U ε
  refine ⟨src,D,c,?_⟩
  intro n hn e ep fit G inst l valid hs vol
  obtain ⟨⟨lo,hi,short⟩,fee,x⟩ := run n (by omega)
  have ne : 0<n := by omega
  have topε := top ab smallε
  have q := ring_log hs
  unfold RingJob
  dsimp only
  cases flag : choose c n with
  | true =>
    simp only [ite_true]
    obtain ⟨L,space₀,price,ok,paid⟩ := long n (by omega) (large hu he topε ne flag)
      e ep fit G l valid hs vol
    exact ⟨L,packed_spend ne x ab q he smallε base (le_max_left ..) (fee c) price,space₀,ok,paid⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have price := rate ε (logb 2 n) _ he topε x (small hu he topε ne flag) q
    exact ⟨packed_spend ne x ab q he smallε base (le_max_right ..) (fee c)
      (paid_packed ne x ab q price),lo,hi,short ε he smallε e ep fit G l valid hs vol⟩

end ThinMatmul.WordRAM.Uniform

