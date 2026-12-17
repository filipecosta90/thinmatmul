import StoreReplay

/-! A single binary string for all sizes at a given positive gap.
The tensor exponent and the rate constants precede the gap. After
fixing the string we can charge any finite preparation time, even on
each probe. This permits reading and decoding the entire string.
The lower cutoff on the size can depend on that charge. -/
namespace ThinMatmul.WordRAM
open Real Cascade Filter
open PackedRam (width lanes lanes_pos blocks)
variable {A B X : ℝ}

theorem stored_clock (ha : 0 < A) (hb : 0 < B) (sum : A+B=2)
    (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R K : ℝ) (C : ℕ), 0 < t ∧ ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
    ∃ (src : Graded) (xs : List Bool) (ok : Literal.Verified xs) (D w : ℕ),
    xs = Literal.encode src ∧ ∀ setup : ℕ, ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      let gen := (Literal.load xs ok).backend
      ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
        (L:ℝ) ≤ K*(2:ℝ)^(R*penalty (ε/4))*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
          ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
            ∃ v, gen u.a u.b u.c (D*(u.a*u.c)) = some v ∧ Tape.read v.tape = some u.body ∧
            let fee := src.fee u.a u.b u.c + setup
            (v.charge fee fee)^2 ≤ 4^t*(d*f) ∧
            v.charge fee fee + u.time h t r (r*width p) d e f +
              Monic.prepare r ≤ L := by
  obtain ⟨j,R,_,supply⟩ := graded_orders ha hb sum
  let G := 3^j+1
  let t := 2*(j+1+0+4)
  have ht : 2*(j+1+0+4) ≤ t := le_rfl
  have ht' : 0 < t := by omega
  let C := ⌈2*X*windowRatio B⌉₊
  let J₀ := Monic.rateField C (factoryRate t C 1 1)
  refine ⟨t,R*t,4*windowRatio B*J₀,C,ht',?_⟩
  intro ε he small
  obtain ⟨src,D,dp,size,all⟩ := supply t (G*2^0) ht' ε he small
  let L := factoryRate t C D 1
  let J := Monic.rateField C L
  let w := wordScale (windowRatio B) A B C (J*C)
  refine ⟨src,Literal.encode src,Literal.certified src,D,w,rfl,?_⟩
  rw [Literal.loaded]
  intro setup
  filter_upwards [all,log_steps ha ht',Backend.big_root ha ht' setup] with N now logs extra
  intro e ep le d f h p r hp hr bound gen
  obtain ⟨o,serve⟩ := now e ep le
  have win := o.win
  have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
    have : 0 < p := by omega
    positivity
  have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
    (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
  have room := address_bound win ha.le hb.le le_rfl le_rfl (block_price win.hh fit J d f) C
  have len := Monic.digits_bits hp r
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
  refine ⟨_,room,(Monic.rate_log hp hr win.hh win.budget win.hl win.hn C L).trans ?_,
    ?_⟩
  · have rp := ratio_pos hb
    have logN := logb_pos (by norm_num : (1:ℝ)<2) win.hn
    have logQ := logb_nonneg (by norm_num : (1:ℝ)<2)
      ((Nat.one_le_cast).mpr (show 1 ≤ p^r from Nat.one_le_pow _ _ (by omega)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc (4*windowRatio B) (J₀:ℝ)]
    exact mul_le_mul_of_nonneg_left (bounded_rate dp size t C 1) (by positivity)
  obtain ⟨good,price⟩ := serve (lanes h (r*width p)) (lanes_pos ..) (small_groups win.hh _)
  change src.fee (root d t) (root e t) (root (blocks f (lanes h (r*width p))) t) ≤
    3^j*(required d f (lanes h (r*width p)) t)^j at price
  change gen.Meets (request d e f (lanes h (r*width p)) t D) at good
  rw [← len] at good
  have built := o.produce (Monic.digits_valid hp r) pos (len.le.trans fit) room.room good
  rw [len] at built
  have run := to_polynomial hp hr win.hh win.budget win.long fit built
  refine ⟨run,?_⟩
  obtain ⟨u,hit,_,_,deadline⟩ := run.1
  obtain ⟨a,b,c⟩ := built_at hit
  have selected' := selected hit
  simp only [request,len,← a,← b] at good selected'
  rw [len] at c
  rw [← c] at good selected'
  rw [← a] at good
  obtain ⟨v,found,_,wd⟩ := good
  rw [Request.run,Backend.issue,found] at selected'
  refine ⟨u,hit,v,found,selected',?_⟩
  let fee := src.fee u.a u.b u.c + setup
  change v.emit.width u.a u.b u.c ≤ D*(u.a*u.c) at wd
  have wd' : v.emit.width u.a u.b u.c ≤ D*required d f (lanes h (r*width p)) t :=
    wd.trans (by rw [a,c];exact le_rfl)
  let s := required d f (lanes h (r*width p)) t
  have low : root d t ≤ s := (required_bound o.hd o.hf (lanes_pos h (r*width p)) ht').1
  have high := o.large.trans low
  have ps : 0 < s := lt_of_lt_of_le (by unfold Named.price;positivity) high
  have access : fee ≤ setupCap G s (j+1) 0 N := by
    unfold fee setupCap G
    rw [a,b,c,pow_zero,mul_one,add_mul,one_mul]
    exact Nat.add_le_add (price.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ps (Nat.le_succ j))))
      ((extra.trans low).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _))
  have paid := half_bill (G:=G) (j:=j+1) (k:=0) v o.hd o.hf (lanes_pos h (r*width p)) ht o.large logs wd'
    fee fee access access
  refine ⟨paid,deadline _ ?_⟩
  have cover := polylog_cap (G:=G) (j:=j+1) (k:=0) (logs.trans (Nat.mul_le_mul_left 2 low))
  conv_rhs => rw [one_mul,a,c]
  exact v.amortize wd' (lt_of_lt_of_le (by unfold Named.price;positivity) high)
    (access.trans cover) (access.trans cover) high (by omega)

/-- The original clock is the zero-surcharge specialization. -/
theorem graded_clock (ha : 0 < A) (hb : 0 < B) (sum : A+B=2)
    (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R K : ℝ) (C : ℕ), 0 < t ∧ ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
    ∃ (src : Graded) (D w : ℕ), ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      let gen := src.plans.backend
      ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
        (L:ℝ) ≤ K*(2:ℝ)^(R*penalty (ε/4))*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
          ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
            ∃ v, gen u.a u.b u.c (D*(u.a*u.c)) = some v ∧ Tape.read v.tape = some u.body ∧
            let fee := src.fee u.a u.b u.c
            (v.charge fee fee)^2 ≤ 4^t*(d*f) ∧
            v.charge fee fee + u.time h t r (r*width p) d e f +
              Monic.prepare r ≤ L := by
  obtain ⟨t,R,K,C,ht,serve⟩ := stored_clock ha hb sum hx
  refine ⟨t,R,K,C,ht,?_⟩
  intro ε he small
  obtain ⟨s,xs,ok,D,w,rfl,all⟩ := serve ε he small
  refine ⟨s,D,w,?_⟩
  have main := all 0
  rw [Literal.loaded] at main
  exact main

end ThinMatmul.WordRAM

