import RamScriptTime

/-! In the thin-last layout the same crop needs no additional
transposition. The loader receives a three-step script on the small
grouped input rectangle. -/
namespace ThinMatmul.WordRAM.Last
open PackedRam (width lanes)
open Real Filter
variable {γ X : ℝ} {t κ : ℕ}

def Clocks (src : Supplier) (D G κ t : ℕ) (γ X : ℝ) : Prop :=
    ∃ (C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := measured n n
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
        Commission src (request n m n (lanes h (r*width p)) t D) true (fun gen =>
          UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled (Monic.digits_valid hp r) (2^(w*h)) h C D t n m G κ
            (Monic.prepare r) L)) ∧
    (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
        0 < lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume l)/logb 2 n) ∧
        Commission src (request n m n (lanes h (lengthBits 0 l)) t D) true (fun gen =>
          Made gen.issue valid (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled valid (2^(w*h)) h C D t n m G κ 0 L))

theorem timed (_hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X)
    (ht : κ+4 ≤ t) (G : ℕ)
    (src : Supplier) (D : ℕ)
    (supply : ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^(1:ℝ)⌉₊
    let f := ⌈(N:ℝ)^(1:ℝ)⌉₊
    Orders 1 1 γ d e f (measured N f) t N D G ∧
      ∀ g, 0 < g → g ≤ measured N f → src.Served (request d e f g t D)) :
    Clocks src D G κ t γ X := by
  let C := ⌈2*X*windowRatio 1⌉₊
  let L := price t C D 1
  let J := Monic.rateField C L
  let w := wordScale (windowRatio 1) 1 1 C (J*C)
  refine ⟨C,w,4*windowRatio 1*J,?_⟩
  filter_upwards [supply] with n ordersN
  intro m hm le h
  have pair := ordersN m hm le
  simp only [Real.rpow_one,Nat.ceil_natCast] at pair
  obtain ⟨o,serve⟩ := pair
  have win := o.win
  simp only [one_mul,one_add_one_eq_two] at win
  have few := charge win gap hm le
  have self : n ≤ ⌈(n:ℝ)^(1:ℝ)⌉₊ := by simp
  constructor
  · intro p r hp hr bound
    have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
      have : 0 < p := by omega
      positivity
    have fit : r*width p ≤ C*h := bit_capacity win.hn win.hl
      (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
    have room := address_bound win zero_le_one zero_le_one self self
      (block_price win.hh fit J n n) C
    have len := Monic.digits_bits hp r
    have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
      rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
    refine ⟨_,room,Monic.rate_log hp hr win.hh win.budget win.hl win.hn C L,
      (serve _ (PackedRam.lanes_pos ..) (small_groups win.hh _)).use ?_⟩
    intro gen good
    simp only [↓reduceIte,← len] at good
    have built := o.produce_last few (Monic.digits_valid hp r) pos (len.le.trans fit)
      room.room good
    rw [len] at built
    have run := as_polynomial hp hr win.hh win.budget win.long fit built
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
    have room := address_bound win zero_le_one zero_le_one self self
      (block_price win.hh fit J n n) C
    refine ⟨_,room,time_log win.hh win.budget win.hl win.hn hs (volume_log l).2 J,
      (serve _ (PackedRam.lanes_pos ..) (small_groups win.hh _)).use ?_⟩
    intro gen good
    simp only [↓reduceIte] at good
    obtain ⟨⟨u,hit,ok,fast,cost⟩,correct⟩ :=
      o.produce_last few valid hs fit room.room good
    have deadline := fun z hz => (cost z hz).trans (Nat.mul_le_mul_right _
      (show L ≤ J from Nat.le_add_right L _))
    refine ⟨⟨⟨u,hit,ok,fast,deadline⟩,correct⟩,u,hit,
      Backend.ledger ht o.hd o.hf hit good rfl rfl o.large
        ((Nat.le_add_right ..).trans_lt room.addresses) ?_⟩
    rw [add_zero];exact deadline

theorem script_times (hg : 0 ≤ γ) (gap : γ < 1/2) (hx : 0 ≤ X)
    (ht : κ+4 ≤ t) (G : ℕ) :
    ∃ (src : Supplier) (D C w : ℕ) (K : ℝ),
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → (m:ℝ) ≤ (n:ℝ)^γ →
    let h := measured n n
    (∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 ((p^r:ℕ):ℝ)/logb 2 n) ∧
        Commission src (request n m n (lanes h (r*width p)) t D) true (fun gen =>
          UsingPolynomial gen.issue hp r (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled (Monic.digits_valid hp r) (2^(w*h)) h C D t n m G κ
            (Monic.prepare r) L)) ∧
    (∀ (U : Type) [AddCommGroup U], ∀ (l : List (Digit U)) (valid : Valid l),
        0 < lengthBits 0 l → (volume l:ℝ) ≤ (n:ℝ)^X →
      ∃ L : ℕ, Space n (windowRatio 1) C h n n L w ∧
        (L:ℝ) ≤ K*((n:ℝ)*n*logb 2 (volume l)/logb 2 n) ∧
        Commission src (request n m n (lanes h (lengthBits 0 l)) t D) true (fun gen =>
          Made gen.issue valid (2^(w*h)) h C D t n m 1 L ∧
          gen.LastInstalled valid (2^(w*h)) h C D t n m G κ 0 L)) := by
  have ht' : 0 < t := by omega
  obtain ⟨src,D,supply⟩ := supplied_orders (A:=1) (B:=1) (by norm_num) (by norm_num) hg
    (by norm_num;exact gap) ht' G
  exact ⟨src,D,timed hg gap hx ht G src D supply⟩

end ThinMatmul.WordRAM.Last
