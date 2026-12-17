import RamFactory
import RamDeadline

/-! Execution after a single isolated template request. The width,
program, and number of lanes at each size are computed from the
integer data. A caller may replace exhaustive search with any verified
template designer. The running-time allowance z is separate from the
semantic specification of the designer. -/
namespace ThinMatmul.WordRAM
open PackedRam (width blocks lanes)
open Straight (Grid)
open Real Filter
variable {A B γ X δ R ρ ε y : ℝ} {d e f t h C W D Z p r k : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)} {s : Designer}

def Produced (s : Designer) (valid : Valid l) (W h C D t d e f Z k : ℕ) : Prop :=
  (∃ u, build s valid W h C D t d e f = some u ∧ u.body.Fits u.a u.b u.c ∧
    u.hardware.chip.Small h ∧
    ∀ z ≤ Z*(u.a*u.c)^t, z + u.time h t l.length (lengthBits 0 l) d e f ≤ k) ∧
  ∀ (op : Instance l) (x : Grid d e → U) (y : Grid e f → U),
    let g := lanes h (lengthBits 0 l)
    executeBy s valid W h C D t d e f op.input (binary l g x) (binary l g y) =
      binary l g (PackedRam.matrix (bi op.op) x y)

theorem Factors.produce (supply : Factors δ R) (shape : ThinShape δ ρ ε y d e f h t)
    (src : Complete s) (valid : Valid l) (d₀ : 0 < d) (e₀ : 0 < e) (f₀ : 0 < f)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (hs : 0 < lengthBits 0 l) (fit : lengthBits 0 l ≤ C*h)
    (cap : capacity h C ≤ W) (short : e ≤ d) (Z : ℕ) :
    let D := factorCost R (ε/4)
    Produced s valid W h C D t d e f Z
      (factoryRate t C D Z * blocks (d*f*lengthBits 0 l) h) := by
  intro D
  obtain ⟨a,b,c,ar,br,cr,ha,hc,side,Q,ok,le⟩ :=
    supply _ _ _ _ _ _ _ _ shape d₀ e₀ f₀ (lanes h (lengthBits 0 l))
      (PackedRam.lanes_pos ..) (small_groups hh _)
  obtain ⟨u,hit,ok',fast,cost,value⟩ := src.estimate valid shape.power hh budget long
    hs fit cap short ha hc ar br cr side ok le Z
  refine ⟨⟨u,hit,ok',fast,cost⟩,?_⟩
  intro op x y g
  rw [executeBy,hit]
  exact value ..

def PolynomialRun (s : Designer) (hp : 2 ≤ p) (r W h C D t d e f Z k : ℕ) : Prop :=
  (∃ u, build s (Monic.digits_valid hp r) W h C D t d e f = some u ∧
    u.body.Fits u.a u.b u.c ∧ u.hardware.chip.Small h ∧
    ∀ z ≤ Z*(u.a*u.c)^t, z + u.time h t r (r*width p) d e f + Monic.prepare r ≤ k) ∧
  ∀ Q : List ℕ, Q.length = r → (∀ i < r, lookup Q i < p) →
    ∀ (x : Grid d e → Monic.V p r) (y : Grid e f → Monic.V p r),
    let g := lanes h (r*width p)
    ∃ w : Grid d f → Monic.V p r,
      polynomial s p r W h C D t d e f Q (binary (Monic.digits hp r) g x)
        (binary (Monic.digits hp r) g y) = binary (Monic.digits hp r) g w ∧
      ∀ {K : Type} [CommRing K], ∀ (φ : ZMod p →+* K) (θ : K), Monic.Root φ θ Q r →
        ∀ i : Grid d f, Monic.value φ θ (w i) = ((List.finRange e).map fun j =>
          Monic.value φ θ (x (i.1,j)) * Monic.value φ θ (y (j,i.2))).sum

theorem to_polynomial {L : ℕ} (hp : 2 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (budget : 2^(16*h) ≤ d*f) (long : h ≤ f)
    (fit : r*width p ≤ C*h)
    (made : Produced s (Monic.digits_valid hp r) W h C D t d e f Z
      (L*blocks (d*f*(r*width p)) h)) :
    PolynomialRun s hp r W h C D t d e f Z
      (Monic.rateField C L*blocks (d*f*(r*width p)) h) := by
  obtain ⟨⟨u,hit,valid,small,cost⟩,res⟩ := made
  rw [Monic.digits_len,Monic.digits_bits] at cost
  refine ⟨⟨u,hit,valid,small,?_⟩,?_⟩
  · intro z hz
    have z₀ : 0 < r*width p := Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have g := PackedRam.total_groups d hh z₀ fit (long.trans (Nat.le_mul_of_pos_right f z₀))
    rw [Monic.rateField,add_mul,mul_assoc (128*_)]
    exact Nat.add_le_add (cost z hz) ((Monic.prepare_bound hh budget fit).trans
      (Nat.mul_le_mul_left _ g))
  intro Q _ _ x y g
  have ok := res (Monic.arithmetic hp r Q) x y
  rw [Monic.digits_bits] at ok
  refine ⟨_,?_,fun φ θ root i => Monic.field_result hp φ θ Q root x y i⟩
  rw [polynomial,dite_eq_left hp]
  exact ok

theorem production (ha : 0 < A) (hb : 0 < B) (hg : 0 ≤ γ)
    (gap : γ < A*B/(A+B)) (hx : 0 ≤ X) (ht : 0 < t) (Z : ℕ) :
    ∃ (D C m : ℕ) (K : ℝ),
    ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^γ →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := cut B N
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      ∃ k : ℕ, Space N (windowRatio B) C h d f k m ∧
        (k:ℝ) ≤ K*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        ∀ s : Designer, Complete s → PolynomialRun s hp r (2^(m*h)) h C D t d e f Z k := by
  obtain ⟨δ,ρ,ε,hδ,small,_,grow⟩ := eventual_thin ha hb hg gap ht
  obtain ⟨R,_,supply⟩ := thin_factors hδ small
  let C := ⌈2*X*windowRatio B⌉₊
  let D := factorCost R (ε/4)
  let L := factoryRate t C D Z
  let U := Monic.rateField C L
  let m := wordScale (windowRatio B) A B C (U*C)
  refine ⟨D,C,m,4*windowRatio B*U,?_⟩
  filter_upwards [grow] with N now
  intro e he le d f h p r hp hr bound
  obtain ⟨hd,hf,short,_,w,y,shape⟩ := now e he le
  have vol : (0:ℝ) < ((p^r:ℕ):ℝ) := by
    have : 0 < p := by omega
    positivity
  have fit : r*width p ≤ C*h := bit_capacity w.hn w.hl
    (by rw [Nat.cast_mul];exact (field_log hp r).2) vol X hx bound
  have room := address_bound w ha.le hb.le le_rfl le_rfl (block_price w.hh fit U d f) C
  have len := Monic.digits_bits hp r
  have pos : 0 < lengthBits 0 (Monic.digits hp r) := by
    rw [len];exact Nat.mul_pos hr (by unfold PackedRam.width;omega)
  refine ⟨_,room,Monic.rate_log hp hr w.hh w.budget w.hl w.hn C L,?_⟩
  intro s src
  have built := supply.produce shape src (Monic.digits_valid hp r) hd he hf w.hh w.budget
    w.long pos (len.le.trans fit) room.room short Z
  rw [len] at built
  exact to_polynomial hp hr w.hh w.budget w.long fit built

end ThinMatmul.WordRAM
