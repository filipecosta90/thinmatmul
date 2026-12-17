import UniformPrice
import UniformGapSigned
import UniformShapeProgram

/-! Uniform signed-integer multiplication. The same decision procedure
works for all gaps, and its cost is included on both branches. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.WordRAM.Uniform
open Real Filter Cascade Aspect
open PackedRam (width)
variable {A B X : ℝ}

def SignedJob (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w c : ℕ)
    (src : IntegerSource) (D n e : ℕ) (A B : ℝ) (H : ℕ) (budget : ℝ) :=
  let d := ⌈(n:ℝ)^A⌉₊
  let f := ⌈(n:ℝ)^B⌉₊
  let h := measured n f
  let g := WordRAM.cut 1 n
  let cost := switchFee c n
  let x := logb 2 n
  if choose c n then
    let gen := src.plans.backend
    ∃ L : ℕ, (cost:ℝ) + L ≤ budget ∧ Space n (windowRatio B) C h d f L w ∧
      Signed.IntegerRun gen.issue (2^(w*h)) h C D H t d e f 1 L ∧
      ∃ u, build gen.issue (Monic.data_valid (Signed.legal h e H))
            (2^(w*h)) h C D t d e f = some u ∧
        src.Billed D t d f u (u.time h t 1 (width (Signed.modulus h e H)) d e f +
          32*(d*e+e*f+d*f)) L
  else
    let z := Mesh.Transition.amount M n
    let P := Mesh.checking T
    (cost:ℝ) + Mesh.Transition.fullRate J (Mesh.power P T)*z ≤ budget ∧
    x ≤ windowRatio 1 * ((v*g:ℕ):ℝ) ∧ ((v*g:ℕ):ℝ) ≤ v*x ∧
    Mesh.Transition.SignedProgram P T J g (2^(v*g)) d e f H z

theorem signed (ha : 0<A) (hb : 0<B) (ab : A+B=2) (hx : 0≤X) :
    ∃ (T : Mesh.Tariff) (J v : ℕ) (M : ℝ) (t C w : ℕ) (R : ℝ) (N₀ : ℕ),
      Mesh.Measured T ∧ 0≤M ∧ 0<t ∧ 0≤R ∧
      ∀ ε : ℝ, 0<ε → ε≤A*B/2 →
        ∃ (src : IntegerSource) (D c : ℕ), ∀ n : ℕ, N₀≤n → ∀ e : ℕ,
          0<e → (e:ℝ)≤(n:ℝ)^(A*B/2-ε) → ∀ H : ℕ, (H:ℝ) ≤ (n:ℝ)^X →
            SignedJob T J v M t C w c src D n e A B H
              (2^(R*penalty ε)*Area A B n) := by
  obtain ⟨T,ht⟩ := Mesh.billing (C:=150001) (@Mesh.Issued)
  obtain ⟨t,R,U,C,w,pt,hr,hu,_,N₀,later⟩ := uniform_signed ha hb ab hx
  obtain ⟨J,v,M,_,hm,early⟩ := Mesh.Transition.signed_program (Mesh.checking T) T ha hb ab hx
  let k := Mesh.power (Mesh.checking T) T
  let G := (Mesh.Transition.fullRate J k:ℝ)
  obtain ⟨S,_,rate⟩ := transition_plain (U+1) G M (by linarith) (by unfold G;positivity) hm
  have base : 0 ≤ max R S := hr.trans (le_max_left ..)
  obtain ⟨N,run⟩ := eventually_atTop.mp (early.and (switch_bound.and log_ge))
  refine ⟨T,J,v,M,t,C,w,max R S+1,max (max N N₀) 1,ht,hm,pt,by linarith,?_⟩
  intro ε he smallε
  obtain ⟨src,D,K,price,long⟩ := later ε he smallε
  let c := cut U ε
  refine ⟨src,D,c,?_⟩
  intro n hn e ep fit H mag
  obtain ⟨⟨lo,hi,short⟩,fee,x⟩ := run n (by omega)
  have ne : 0<n := by omega
  have topε := top ab smallε
  unfold SignedJob
  dsimp only
  cases flag : choose c n with
  | true =>
    simp only [ite_true]
    obtain ⟨space₀,ok,paid⟩ := long n (by omega) (large hu he topε ne flag) e ep fit H mag
    refine ⟨_,?_,space₀,ok,paid⟩
    apply plain_spend ne x ab he smallε base (le_max_left ..) (fee c)
    rw [Nat.cast_mul,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right price (by positivity)
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    have time := rate ε (logb 2 n) he topε x (small hu he topε ne flag)
    refine ⟨?_,lo,hi,short ε he smallε e ep fit H mag⟩
    exact plain_spend ne x ab he smallε base (le_max_right ..) (fee c)
      (time.trans (mul_le_mul_of_nonneg_left (pow_area ne ab) (by positivity)))

end ThinMatmul.WordRAM.Uniform

