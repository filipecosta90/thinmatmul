import FieldLaunch
import UniformPrice

/-! One cutoff independent of the gap for the packed field bound.
The stored program selects an algorithm by comparing finite tapes.
The first inequality in either branch includes this comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
variable {A B X U V R M ε x : ℝ} {C n d e f p r w L t : ℕ}
variable {T : Mesh.Tariff}

open PackedRam (width)
def FieldJob (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w c : ℕ)
    (src : IntegerSource) (D n e : ℕ) (A B : ℝ) (hp : 2≤p) (r : ℕ) (budget : ℝ) :=
  let d := ⌈(n:ℝ)^A⌉₊
  let f := ⌈(n:ℝ)^B⌉₊
  let h := measured n f
  let g := WordRAM.cut 1 n
  let cost := switchFee c n
  let x := logb 2 n
  if choose c n then
    let gen := src.plans.backend
    ∃ L : ℕ, (cost:ℝ) + L ≤ budget ∧ Space n (windowRatio B) C h d f L w ∧
      PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
      ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
        src.Billed D t d f u (u.time h t r (r*width p) d e f + Monic.prepare r) L
  else
    let z := (2:ℝ)^(envelope M x*x)
    let P := Mesh.checking T
    (cost:ℝ) + Mesh.Field.full J (Mesh.power P T)*z ≤ budget ∧
    x ≤ windowRatio 1 * ((v*g:ℕ):ℝ) ∧ ((v*g:ℕ):ℝ) ≤ v*x ∧
    Mesh.Field.Run P T J g v d e f hp r z ∧ Mesh.Field.Program P T J g v d e f hp r z

theorem field (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hx : 0≤X) :
    ∃ (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w : ℕ) (R : ℝ) (N₀ : ℕ),
      Mesh.Measured T ∧ 0≤M ∧ 0<t ∧ 0≤R ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 →
        ∃ (src : IntegerSource) (D c : ℕ), ∀ n : ℕ, N₀≤n → ∀ e : ℕ,
          0<e → (e:ℝ)≤(n:ℝ)^(A*B/2-ε) → ∀ p r : ℕ, ∀ hp : 2≤p, 0<r →
          ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X → FieldJob T J v M t C w c src D n e A B hp r
            (2^(R*penalty ε)*target A B n (logb 2 ((p^r:ℕ):ℝ))) := by
  obtain ⟨T,ht⟩ := Mesh.billing (C:=150001) (@Mesh.Issued)
  obtain ⟨t,R,U,C,w,pt,hr,hu,_,N₀,later⟩ := uniform_field ha hb ab hx
  obtain ⟨J,v,M,hm,early⟩ := early_field T ha hb ab hx
  let k := Mesh.power (Mesh.checking T) T
  let H := (Mesh.Field.full J k:ℝ)
  obtain ⟨S,_,rate⟩ := transition_rate (U+1) H M (by linarith) (by unfold H;positivity) hm
  have base : 0 ≤ max R S := hr.trans (le_max_left ..)
  obtain ⟨N,run⟩ := eventually_atTop.mp (early.and (switch_bound.and log_ge))
  refine ⟨T,J,v,M,t,C,w,max R S+1,max (max N N₀) 1,ht,hm,pt,by linarith,?_⟩
  intro ε he smallε
  obtain ⟨src,D,long⟩ := later ε he smallε
  let c := cut U ε
  refine ⟨src,D,c,?_⟩
  intro n hn e ep fit p r hp rp vol
  obtain ⟨⟨lo,hi,short⟩,fee,x⟩ := run n (by omega)
  have ne : 0<n := by omega
  have topε := top ab smallε
  have q : 1 ≤ logb 2 ((p^r:ℕ):ℝ) := by
    rw [le_logb_iff_rpow_le (by norm_num) (by positivity),Real.rpow_one]
    exact_mod_cast hp.trans (Nat.le_self_pow rp.ne' p)
  unfold FieldJob
  dsimp only
  cases flag : choose c n with
  | true =>
    simp only [ite_true]
    obtain ⟨L,space₀,price,ok,paid⟩ := long n (by omega) (large hu he topε ne flag)
      e ep fit p r hp rp vol
    exact ⟨L,packed_spend ne x ab q he smallε base (le_max_left ..) (fee c) price,space₀,ok,paid⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have price := rate ε (logb 2 n) _ he topε x (small hu he topε ne flag) q
    have run₀ := short ε he smallε e ep fit p r hp rp vol
    exact ⟨packed_spend ne x ab q he smallε base (le_max_right ..) (fee c)
      (paid_packed ne x ab q price),lo,hi,run₀,run₀.program⟩

end ThinMatmul.WordRAM.Uniform
