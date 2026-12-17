import RamComputed
import RamLastDeadline
/-! Use the same integer assembler on the transposed small shape.
The operand order in each product does not change. -/
namespace ThinMatmul.WordRAM.Last
open Real Filter Straight
open PackedRam (width lanes lanes_pos blocks)
variable {R δ ρ ε y γ X : ℝ} {n m t h C W D Z k p r : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)} {src : Designer}

def permute (src : Designer) : Designer := fun a b c => src a c b

def contractBy (src : Designer) (valid : Valid l) (W h C D t n m : ℕ)
    (T X Y : List ℕ) : List ℕ :=
  let g := lanes h (lengthBits 0 l)
  match build (permute src) valid W h C D t n m n with
  | none => []
  | some u =>
    productPlan u.body u.hardware.chip W h g l.length (lengthBits 0 l)
      u.a u.b u.c t n n m T X Y

def polynomial (src : Designer) (p r W h C D t n m : ℕ) (Q X Y : List ℕ) :=
  if hp : 2 ≤ p then
    contractBy src (Monic.digits_valid hp r) W h C D t n m (Monic.table p r Q) X Y
  else []

def elapsed (u : Kit C) (h t k s n m : ℕ) :=
  let g := lanes h s
  rootTime n m (blocks n g) t + clock u.body u.hardware.chip h g k u.a u.b u.c t n m

def Made (src : Designer) (valid : Valid l) (W h C D t n m Z k : ℕ) : Prop :=
  (∃ u, build (permute src) valid W h C D t n m n = some u ∧
      u.body.Fits u.a u.c u.b ∧ u.hardware.chip.Small h ∧
      ∀ z ≤ Z*(u.a*u.c)^t, z + elapsed u h t l.length (lengthBits 0 l) n m ≤ k) ∧
  ∀ (op : Instance l) (x : Grid n n → U) (y : Grid n m → U),
    let g := lanes h (lengthBits 0 l)
    contractBy src valid W h C D t n m op.input (binary l g x) (binary l g y) =
      binary l g (PackedRam.matrix (bi op.op) x y)

def price (t C D Z : ℕ) := rateLast t C D (Z+(32+t)*9)

theorem generate_last (F : Factors δ R) (s : ThinShape δ ρ ε y n m n h t)
    (complete : Complete src) (n₀ : 0 < n) (m₀ : 0 < m)
    (hh : 0 < h) (budget : 2^(16*h) ≤ n*n) (long : h ≤ n) (few : m*h*h ≤ n)
    (hs : 0 < lengthBits 0 l) (size : lengthBits 0 l ≤ C*h) (valid : Valid l)
    (capacity : WordRAM.capacity h C ≤ W) (Z : ℕ) :
    let D := 1 + 3*factorCost R (ε/4)
    Made src valid W h C D t n m Z (price t C D Z * blocks (n*n*lengthBits 0 l) h) := by
  intro D
  let g := lanes h (lengthBits 0 l)
  have hg := lanes_pos h (lengthBits 0 l)
  obtain ⟨a,b,c,ra,rb,rc,ha,hc,side,Q,good,work⟩ := F _ _ _ _ _ _ _ _ s n₀ m₀ n₀
    g hg (small_groups hh _)
  have hb : 0 < b := by
    by_contra! bad
    have := m₀.trans_le rb.1
    rw [show b = 0 by omega,zero_pow s.power.ne'] at this
    contradiction
  obtain ⟨P,proof,_,le⟩ := Bilinear.transpose good
  have bound : P.work ≤ D*(a*c) := by unfold D;rw [add_mul,one_mul,mul_assoc];omega
  obtain ⟨P',hit,ok,cost⟩ := complete bound proof
  obtain ⟨v,built,fast,correct⟩ := makeChip_ok valid hh hs size capacity
  let u : Kit C := ⟨a,b,c,machine P',v⟩
  have made : build (permute src) valid W h C D t n m n = some u := by
    unfold g at rc
    simp only [build,(root_at s.power ra).1,(root_at s.power rb).1,
      (root_at s.power rc).1,template,permute,hit,built]
    rfl
  refine ⟨⟨u,made,machine_fits _,fast,?_⟩,?_⟩
  · intro z hz
    have width : (machine P').width a b c ≤ D*(a*c) := by
      rw [Program.width,machine,work_lower]
      exact max_le cost (by unfold D;rw [add_mul,one_mul,mul_assoc];omega)
    have gl : g ≤ h := small_groups hh _
    have excess := moves_bound hg ((Nat.mul_le_mul (Nat.mul_le_mul_left m gl) gl).trans few)
    have groups := PackedRam.total_groups n hh hs size (long.trans (Nat.le_mul_of_pos_right n hs))
    have mn : m ≤ n := (Nat.le_mul_of_pos_right m hh).trans
      ((Nat.le_mul_of_pos_right _ hh).trans few)
    have init := Nat.add_le_add hz (root_time s.power ha hc ra rb rc (root_le mn ra rb))
    dsimp only [u] at init
    rw [← add_mul] at init
    rw [elapsed,clock,elapsed_swap,← add_assoc,← add_assoc,price,rateLast,mul_assoc _ 4]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ groups)
    rw [add_mul,mul_assoc (128+_)]
    exact Nat.add_le_add (raised_time hh budget hs size ha hc ra rc fast width init le_rfl)
      (Nat.mul_le_mul (chip_slot fast) excess)
  · intro op x y g
    rw [contractBy,made]
    exact contraction_correct op correct hs hg ha hb P' ok t ra.1 rc.1 rb.1 x y

def UsingPolynomial (src : Designer) (hp : 2 ≤ p) (r W h C D t n m Z k : ℕ) : Prop :=
  (∃ u, build (permute src) (Monic.digits_valid hp r) W h C D t n m n = some u ∧
      u.body.Fits u.a u.c u.b ∧ u.hardware.chip.Small h ∧
      ∀ z ≤ Z*(u.a*u.c)^t, z + elapsed u h t r (r*width p) n m + Monic.prepare r ≤ k) ∧
  ∀ Q : List ℕ, Q.length = r → (∀ i < r, lookup Q i < p) →
    ∀ (x : Grid n n → Monic.V p r) (y : Grid n m → Monic.V p r),
    let g := lanes h (r*width p)
    ∃ w : Grid n m → Monic.V p r,
      polynomial src p r W h C D t n m Q (binary (Monic.digits hp r) g x)
        (binary (Monic.digits hp r) g y) = binary (Monic.digits hp r) g w ∧
      ∀ {K : Type} [CommRing K], ∀ (φ : ZMod p →+* K) (θ : K), Monic.Root φ θ Q r →
        ∀ i : Grid n m, Monic.value φ θ (w i) = ((List.finRange n).map fun j =>
          Monic.value φ θ (x (i.1,j)) * Monic.value φ θ (y (j,i.2))).sum

theorem as_polynomial {L : ℕ} (hp : 2 ≤ p) (hr : 0 < r)
    (hh : 0 < h) (budget : 2^(16*h) ≤ n*n) (long : h ≤ n)
    (fit : r*width p ≤ C*h)
    (made : Made src (Monic.digits_valid hp r) W h C D t n m Z
      (L*blocks (n*n*(r*width p)) h)) :
    UsingPolynomial src hp r W h C D t n m Z
      (Monic.rateField C L*blocks (n*n*(r*width p)) h) := by
  obtain ⟨⟨u,hit,valid,small,cost⟩,res⟩ := made
  rw [Monic.digits_len,Monic.digits_bits] at cost
  refine ⟨⟨u,hit,valid,small,?_⟩,?_⟩
  · intro z hz
    have z₀ : 0 < r*width p := Nat.mul_pos hr (by unfold PackedRam.width;omega)
    have g := PackedRam.total_groups n hh z₀ fit (long.trans (Nat.le_mul_of_pos_right n z₀))
    rw [Monic.rateField,add_mul,mul_assoc (128*_)]
    exact Nat.add_le_add (cost z hz) ((Monic.prepare_bound hh budget fit).trans
      (Nat.mul_le_mul_left _ g))
  intro Q _ _ x y g
  have ok := res (Monic.arithmetic hp r Q) x y
  rw [Monic.digits_bits] at ok
  refine ⟨_,?_,fun φ θ root i => Monic.field_result hp φ θ Q root x y i⟩
  rw [polynomial,dite_eq_left hp]
  exact ok

end ThinMatmul.WordRAM.Last
