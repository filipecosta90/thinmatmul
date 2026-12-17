import RamGapRates

/-! The packed polynomial-basis clock with a gap-independent prefactor.
The bit cost of script generation and access is parameterized by a
polynomial in the small area times a power of the input bit length. -/
namespace ThinMatmul.WordRAM
open Real Cascade Filter
open PackedRam (width lanes lanes_pos)
variable {A B X : ℝ} {t j k : ℕ}

theorem script_gap_time (ha : 0 < A) (hb : 0 < B) (sum : A+B=2)
    (hx : 0 ≤ X) (ht : 2*(j+k+4) ≤ t) (G : ℕ) :
    ∃ (R K : ℝ) (C : ℕ), ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
    ∃ D w : ℕ, ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      let g := lanes h (r*width p)
      ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
        (L:ℝ) ≤ K*(2:ℝ)^(R*penalty (ε/4))*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        Provision (request d e f g t D) false (fun gen =>
          PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
          ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
            ∃ v, gen u.a u.b u.c (D*(u.a*u.c)) = some v ∧ Tape.read v.tape = some u.body ∧
            ∀ buildCost callCost : ℕ,
              buildCost ≤ setupCap G (u.a*u.c) j k N →
              callCost ≤ setupCap G (u.a*u.c) j k N →
              (v.charge buildCost callCost)^2 ≤ 4^t*(d*f) ∧
              v.charge buildCost callCost + u.time h t r (r*width p) d e f +
                Monic.prepare r ≤ L) := by
  have ht' : 0 < t := by omega
  obtain ⟨R,_,supply⟩ := orders_gap ha hb sum ht' (G*2^k)
  let C := ⌈2*X*windowRatio B⌉₊
  let J₀ := Monic.rateField C (factoryRate t C 1 1)
  refine ⟨R*t,4*windowRatio B*J₀,C,?_⟩
  intro ε he small
  obtain ⟨D,dp,size,all⟩ := supply ε he small
  let L := factoryRate t C D 1
  let J := Monic.rateField C L
  let w := wordScale (windowRatio B) A B C (J*C)
  refine ⟨D,w,?_⟩
  filter_upwards [all,log_steps ha ht'] with N now logs
  intro e ep le d f h p r hp hr bound g
  have o := now e ep le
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
    o.quoted _,?_⟩
  · have rp := ratio_pos hb
    have logN := logb_pos (by norm_num : (1:ℝ)<2) win.hn
    have logQ := logb_nonneg (by norm_num : (1:ℝ)<2)
      ((Nat.one_le_cast).mpr (show 1 ≤ p^r from Nat.one_le_pow _ _ (by omega)))
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc (4*windowRatio B) (J₀:ℝ)]
    exact mul_le_mul_of_nonneg_left (bounded_rate dp size t C 1) (by positivity)
  intro gen good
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
  intro make call produce access
  change v.emit.width u.a u.b u.c ≤ D*(u.a*u.c) at wd
  have wd' : v.emit.width u.a u.b u.c ≤ D*required d f (lanes h (r*width p)) t :=
    wd.trans (by rw [a,c];exact le_rfl)
  rw [a,c] at produce access
  have paid := half_bill v o.hd o.hf (lanes_pos h (r*width p)) ht o.large logs wd'
    make call produce access
  refine ⟨paid,deadline _ ?_⟩
  have low := (required_bound o.hd o.hf (lanes_pos h (r*width p)) ht').1
  have cover := polylog_cap (G:=G) (j:=j) (k:=k) (logs.trans (Nat.mul_le_mul_left 2 low))
  have high := o.large.trans low
  conv_rhs => rw [one_mul,a,c]
  exact v.amortize wd' (lt_of_lt_of_le (by unfold Named.price;positivity) high)
    (produce.trans cover) (access.trans cover) high (by omega)

end ThinMatmul.WordRAM
