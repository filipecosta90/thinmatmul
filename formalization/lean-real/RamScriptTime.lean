import RamOrdersRun
import RamOrders

/-! Both the existence of the three-stage script at the actual request
and the time for any conforming script are proved here. Selection and
materialization of the script itself have a separate bit-operation
allowance in Backend.Invoice. -/
namespace ThinMatmul.WordRAM
open Real Filter
open PackedRam (lanes lanes_pos width blocks)
variable {A B γ X : ℝ} {t κ : ℕ}

/-- The requested ordinary or transposed program has a three-stage
witness. Execution works for any implementation that returns a fitting
named program at this one request. -/
structure Provision (q : Request) (turn : Bool) (result : Backend → Prop) : Prop where
  possible : Quoted q
  run : ∀ gen : Backend, gen.Meets (if turn then q.transposed else q) → result gen

theorem Provision.middle {q : Request} {result : Backend → Prop} (p : Provision q false result) :
    ∃ u : Offer q.a q.b q.c, result u.middle.pack.backend := by
  obtain ⟨u,good,_⟩ := p.possible.ready
  exact ⟨u,p.run _ good⟩

theorem Provision.last {q : Request} {result : Backend → Prop} (p : Provision q true result) :
    ∃ u : Offer q.a q.b q.c, result u.last.pack.backend := by
  obtain ⟨u,_,good⟩ := p.possible.ready
  exact ⟨u,p.run _ good⟩

/-- One fixed table supplies every request at every sufficiently large
dimension. The result also holds for any other backend meeting that
same request. -/
structure Commission (s : Supplier) (q : Request) (turn : Bool) (result : Backend → Prop) : Prop where
  served : s.Served q
  actual : result (if turn then s.last.backend else s.middle.backend)
  provision : Provision q turn result

theorem Supplier.Served.use {s : Supplier} {q : Request} {turn : Bool} {result : Backend → Prop}
    (h : s.Served q)
    (apply : ∀ gen : Backend, gen.Meets (if turn then q.transposed else q) → result gen) :
    Commission s q turn result := by
  refine ⟨h,?_,h.quoted,apply⟩
  cases turn
  · exact apply _ h.active.1
  · exact apply _ h.active.2

def Clocks (src : Supplier) (D G κ t : ℕ) (A B γ X : ℝ) : Prop :=
    ∃ (C w C₁ w₁ K₁ : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
          Commission src (request d e f (lanes h (r*width p)) t D) false (fun gen =>
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
            gen.Installed (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f G κ
              (Monic.prepare r) L)) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
          Commission src (request d e f (lanes h (lengthBits 0 l)) t D) false (fun gen =>
            Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
            gen.Installed valid (2^(w*h)) h C D t d e f G κ 0 L)) ∧
      (∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
        Space N (windowRatio B) C₁ h d f (K₁*(d*f)) w₁ ∧
        Commission src (request d e f 1 t D) false (fun gen =>
          Signed.IntegerRun gen.issue (2^(w₁*h)) h C₁ D H t d e f 1 (K₁*(d*f)) ∧
          gen.Installed (Monic.data_valid (Signed.legal h e H)) (2^(w₁*h)) h C₁ D t d e f
            G κ (32*(d*e + e*f + d*f)) (K₁*(d*f))))

theorem timed (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (_gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : κ+4 ≤ t) (G : ℕ)
    (src : Supplier) (D : ℕ)
    (supply : ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    Orders A B γ d e f (measured N f) t N D G ∧
      ∀ g, 0 < g → g ≤ measured N f → src.Served (request d e f g t D)) :
    Clocks src D G κ t A B γ X := by
  let C := ⌈2*X*windowRatio B⌉₊
  let C₁ := 3*(expBits (windowRatio B) γ + expBits (windowRatio B) X)+2
  let L := factoryRate t C D 1
  let J := Monic.rateField C L
  let w := wordScale (windowRatio B) A B C (J*C)
  let K₁ := factoryRate t C₁ D 1*C₁ + 96
  let w₁ := wordScale (windowRatio B) A B C₁ K₁
  refine ⟨C,w,C₁,w₁,K₁,4*windowRatio B*J,?_⟩
  filter_upwards [supply] with N ordersN
  intro e he le d f h
  obtain ⟨o,serve⟩ := ordersN e he le
  have win := o.win
  refine ⟨?_,?_,?_⟩
  · intro p r hp hr bound
    have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
      have : 0 < p := by omega
      positivity
    have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
      (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (block_price win.hh fit J d f) C
    have len := Monic.digits_bits hp r
    have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
      rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
    refine ⟨_,room,Monic.rate_log hp hr win.hh win.budget win.hl win.hn C L,
      (serve _ (PackedRam.lanes_pos ..) (small_groups win.hh _)).use ?_⟩
    intro gen good
    simp only [Bool.false_eq_true,↓reduceIte,← len] at good
    have built := o.produce (Monic.digits_valid hp r) pos (len.le.trans fit) room.room good
    rw [len] at built
    have run := to_polynomial hp hr win.hh win.budget win.long fit built
    refine ⟨run,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := run.1
    refine ⟨u,hit,Backend.ledger ht o.hd o.hf hit good rfl rfl o.large
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [Monic.digits_len,Monic.digits_bits]
    intro z pay
    rw [← add_assoc];exact deadline z pay
  · intro U inst l valid hs bound
    have vol : (0:ℝ) < volume l := by exact_mod_cast (volume_bounds l).1
    have fit := bit_capacity win.hn win.hl (volume_log l).2 vol X hx bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (block_price win.hh fit J d f) C
    refine ⟨_,room,time_log win.hh win.budget win.hl win.hn hs (volume_log l).2 J,
      (serve _ (PackedRam.lanes_pos ..) (small_groups win.hh _)).use ?_⟩
    intro gen good
    simp only [Bool.false_eq_true,↓reduceIte] at good
    obtain ⟨⟨u,hit,ok,fast,cost⟩,correct⟩ := o.produce valid hs fit room.room good
    have deadline := fun z hz => (cost z hz).trans (Nat.mul_le_mul_right _
      (show L ≤ J from Nat.le_add_right L _))
    refine ⟨⟨⟨u,hit,ok,fast,deadline⟩,correct⟩,u,hit,
      Backend.ledger ht o.hd o.hf hit good rfl rfl o.large
        ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [add_zero];exact deadline
  · intro H bound
    obtain ⟨mid,mag⟩ := input_capacity win.hn win.hl hg hx le bound
    have room := address_bound win ha.le hb.le le_rfl le_rfl (le_refl (K₁*(d*f))) C₁
    have len := Signed.data_bits h e H
    have fit := Signed.bits_fit win.hh mid mag
    have pos : 0 < lengthBits 0 (Monic.data (Signed.legal h e H)) := by
      rw [len];unfold PackedRam.width;omega
    refine ⟨room,(serve 1 (by decide) win.hh).use ?_⟩
    intro gen good
    simp only [Bool.false_eq_true,↓reduceIte] at good
    rw [← Signed.one_lane h e H] at good
    have built := o.produce (Monic.data_valid (Signed.legal h e H)) pos
      (len.le.trans fit) room.room good
    rw [len] at built
    have run := Signed.to_integer win.hh o.short o.small fit built
    refine ⟨run,?_⟩
    obtain ⟨u,hit,_,_,deadline⟩ := run.1
    refine ⟨u,hit,Backend.ledger ht o.hd o.hf hit good rfl rfl o.large
      ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [Signed.data_bits]
    intro z pay
    rw [← add_assoc];exact deadline z pay

theorem script_times (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : κ+4 ≤ t) (G : ℕ) :
    ∃ (src : Supplier) (D C w C₁ w₁ K₁ : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
          Commission src (request d e f (lanes h (r*width p)) t D) false (fun gen =>
            PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
            gen.Installed (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f G κ
              (Monic.prepare r) L)) ∧
      (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
          0 < lengthBits 0 l → (volume l:ℝ) ≤ (N:ℝ)^X →
        ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
          (L:ℝ) ≤ K*((d:ℝ)*f*logb 2 (volume l)/logb 2 N) ∧
          Commission src (request d e f (lanes h (lengthBits 0 l)) t D) false (fun gen =>
            Produced gen.issue valid (2^(w*h)) h C D t d e f 1 L ∧
            gen.Installed valid (2^(w*h)) h C D t d e f G κ 0 L)) ∧
      (∀ H : ℕ, (H:ℝ) ≤ (N:ℝ)^X →
        Space N (windowRatio B) C₁ h d f (K₁*(d*f)) w₁ ∧
        Commission src (request d e f 1 t D) false (fun gen =>
          Signed.IntegerRun gen.issue (2^(w₁*h)) h C₁ D H t d e f 1 (K₁*(d*f)) ∧
          gen.Installed (Monic.data_valid (Signed.legal h e H)) (2^(w₁*h)) h C₁ D t d e f
            G κ (32*(d*e + e*f + d*f)) (K₁*(d*f)))) := by
  have ht' : 0 < t := by omega
  obtain ⟨src,D,supply⟩ := supplied_orders ha hb hg gap ht' G
  exact ⟨src,D,timed ha hb hg gap hx ht G src D supply⟩

end ThinMatmul.WordRAM
