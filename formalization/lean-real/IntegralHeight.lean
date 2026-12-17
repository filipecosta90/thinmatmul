import IntegralAlgebra

/-!
# Heights in the integral Fourier algebra

In one variable, reduce the exponent modulo its prime power.
A high power then needs just one copy of the monic relation,
and the remaining terms have different exponents below the degree.
The tower coordinates are products of these one-variable coordinates.
-/
namespace ThinMatmul.IntegralAlgebra
open ThinMatmul.Panel
open Fourier (Order)
noncomputable section
variable {R : Type} [Lean.Grind.CommRing R] {M : ℕ}

private theorem sum_step (q : Order) (t i : ℕ) :
    let z := total (List.range (q.p-1)) (fun j =>
      if q.stride*j + t = i then (1:R) else 0)
    z = 0 ∨ z = 1 := by
  dsimp only
  by_cases exists_j : ∃ j ∈ List.range (q.p-1), q.stride*j + t = i
  · obtain ⟨k,hk,rfl⟩ := exists_j
    right
    refine Eq.trans ?_ ((total_delta _ List.nodup_range k (1:R)).trans (ite_eq_left hk))
    apply total_congr
    intro j _
    have eq : q.stride*j + t = q.stride*k + t ↔ k = j := by
      rw [Nat.add_right_cancel_iff,Nat.mul_right_inj q.stride_pos.ne',eq_comm]
    simp only [eq]
  · left
    refine Eq.trans ?_ (total_zero (List.range (q.p-1)))
    apply total_congr
    intro j hj
    exact ite_eq_right fun eq => exists_j ⟨j,hj,eq⟩

theorem one_variable (q : Order) (i : Fin (q.relation R).degree) (n : ℕ) :
    let z := ((q.relation R).X ^ n).val i
    z = 0 ∨ z = 1 ∨ z = -1 := by
  let r := q.relation R
  have small (s : ℕ) (h : s < q.degree) :
      (r.X ^ s).val i = if s = i.val then 1 else 0 := by
    rw [r.X_small ⟨s,h⟩]
    simp [Monic.Rule.basis,Fin.ext_iff]
  have ord : r.X ^ q.size = 1 := (q.root (K := R)).order
  change (r.X ^ n).val i = 0 ∨ (r.X ^ n).val i = 1 ∨ (r.X ^ n).val i = -1
  rw [Fourier.periodic ord]
  have hn := Nat.mod_lt n q.size_pos
  generalize n % q.size = m at *
  by_cases low : m < q.degree
  · rw [small _ low]; split <;> simp
  let t := m-q.degree
  have bound : t < q.stride := by unfold t; have := q.degree_eq; omega
  have eq : q.stride*(q.p-1)+t = m :=
    Nat.add_sub_of_le (Nat.le_of_not_lt low)
  have rel := Fourier.geom_add (r.X ^ q.stride) (q.p-1) 1
  rw [Nat.sub_add_cancel q.prime_pos,Fourier.geom_one,Lean.Grind.Semiring.mul_one,
    ← Fourier.pow_mul,show Fourier.geom (r.X ^ q.stride) q.p = 0 from q.vanishes] at rel
  have step := congrArg (fun x => (x*r.X^t).val i) rel
  rw [Lean.Grind.Semiring.zero_mul,r.zero_val,Lean.Grind.Semiring.right_distrib,
    ← Lean.Grind.Semiring.pow_add,eq,r.add_val,Fourier.geom,
    through_total _ _ (fun y => y * r.X^t) (fun a b => Lean.Grind.Semiring.right_distrib a b _),
    r.val_total] at step
  have low_eq : total (List.range (q.p-1)) (fun j => ((r.X^q.stride)^j * r.X^t).val i) =
      total (List.range (q.p-1)) (fun j => if q.stride*j+t = i.val then (1:R) else 0) := by
    apply total_congr
    intro j hj
    have h := Nat.mul_le_mul_left q.stride (List.mem_range.mp hj)
    rw [Nat.mul_succ] at h
    rw [← Fourier.pow_mul,← Lean.Grind.Semiring.pow_add,small]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left bound _) h
  rw [low_eq] at step
  rcases sum_step (R := R) q t i.val with h|h <;> rw [h] at step <;> grind


abbrev A (l : List Order) := Fourier.Algebra.make ℤ l
abbrev Remainder (q : Order) (l : List Order) := q.relation (A l).E

/-- Monomials allow arbitrary exponents, so multiplication is closed
without first reducing the exponents. -/
def Monomial : (l : List Order) → (A l).E → Prop
  | [],x => x = 1
  | q::l,x => ∃ (n : ℕ) (y : (A l).E), Monomial l y ∧
      x = (Remainder q l).X^n * (Remainder q l).coordinates.embed y

variable {l : List Order} {x y : (A l).E}

theorem one (l : List Order) : Monomial l 1 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    refine ⟨0,1,ih,?_⟩
    let r := Remainder q l
    change (1 : r.E) = r.X^0 * r.coordinates.embed 1
    rw [r.coordinates.embed_one,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]

private theorem rearrange (a b c d : R) : a*b*(c*d) = a*c*(b*d) := by grind

theorem Monomial.mul (hx : Monomial l x) (hy : Monomial l y) : Monomial l (x*y) := by
  induction l with
  | nil =>
    rw [Monomial] at hx hy ⊢
    rw [hx,hy,Lean.Grind.Semiring.one_mul]
  | cons q l ih =>
    obtain ⟨n,u,hu,rfl⟩ := hx
    obtain ⟨m,v,hv,rfl⟩ := hy
    refine ⟨n+m,u*v,ih hu hv,?_⟩
    let r := Remainder q l
    change r.X^n * r.coordinates.embed u * (r.X^m * r.coordinates.embed v) =
      r.X^(n+m)*r.coordinates.embed (u*v)
    rw [Lean.Grind.Semiring.pow_add,r.coordinates.mul]
    exact rearrange _ _ _ _

theorem Monomial.pow (hx : Monomial l x) (n : ℕ) : Monomial l (x^n) := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; exact one _
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact ih.mul hx

theorem basis (l : List Order) (i : Fin (Fourier.rank l)) :
    Monomial l ((A l).D.base i) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    let D := (A l).D
    exact ⟨(Copies.major D.pos i).val,D.base (Copies.minor D.pos i),ih _,rfl⟩

theorem variable_monomial (l : List Order) (q : Order) (h : q ∈ l) :
    Monomial l ((A l).z q h) := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    let r := Remainder p l
    change Monomial (p::l) (if e : q = p then r.X else
      r.coordinates.embed ((A l).z q ((List.mem_cons.mp h).resolve_left e)))
    by_cases ne : q = p
    · erw [dite_eq_left ne]
      refine ⟨1,1,one _,?_⟩
      rw [Lean.Grind.Semiring.pow_one,r.coordinates.embed_one,Lean.Grind.Semiring.mul_one]
    · erw [dite_eq_right ne]
      refine ⟨0,_,ih ((List.mem_cons.mp h).resolve_left ne),?_⟩
      rw [Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]

theorem root_monomial (p : Part M) : Monomial (SmoothOrders.orders M) (root p) :=
  (variable_monomial _ p.q p.chosen).pow _


theorem coord_zero {a : ℕ} (D : Copies.Coordinates ℤ R a) (i : Fin a) :
    D.coord i 0 = 0 := by
  have eq := D.add i 0 0
  rw [Lean.Grind.Semiring.add_zero] at eq
  omega

theorem coord_neg {a : ℕ} (D : Copies.Coordinates ℤ R a) (i : Fin a) (x : R) :
    D.coord i (-x) = -D.coord i x := by
  have eq := D.add i (-x) x
  rw [Lean.Grind.Ring.neg_add_cancel,coord_zero] at eq
  omega

private theorem step_height {a : ℕ} (D : Copies.Coordinates ℤ R a) (i : Fin a) (u v : R)
    (hu : u = 0 ∨ u = 1 ∨ u = -1) (hv : (D.coord i v).natAbs ≤ 1) :
    (D.coord i (u*v)).natAbs ≤ 1 := by
  rcases hu with rfl | rfl | rfl
  · rw [Lean.Grind.Semiring.zero_mul,coord_zero]; decide
  · rw [Lean.Grind.Semiring.one_mul]; exact hv
  · have eq : -(1:R)*v = -v := by grind
    rw [eq,coord_neg,Int.natAbs_neg]
    exact hv

theorem Monomial.height (hx : Monomial l x) (i : Fin (Fourier.rank l)) :
    ((A l).D.coord i x).natAbs ≤ 1 := by
  induction l with
  | nil =>
    rw [Monomial] at hx
    rw [hx]; exact Nat.le_refl _
  | cons q l ih =>
    obtain ⟨n,u,hu,rfl⟩ := hx
    let D := (A l).D
    let r := Remainder q l
    let j : Fin r.degree := Copies.major D.pos i
    let k := Copies.minor D.pos i
    change (D.coord k (r.coordinates.coord j (r.X^n*r.coordinates.embed u))).natAbs ≤ 1
    rw [r.coordinates.linear]
    exact step_height D k _ _ (one_variable q j n) (ih hu k)

theorem structure_constant (i j k : Fin (Fourier.rank l)) :
    ((A l).D.coord i ((A l).D.base j * (A l).D.base k)).natAbs ≤ 1 :=
  ((basis l j).mul (basis l k)).height i

theorem root_power (p : Part M) (n : ℕ) (i : Fin (Fourier.rank (SmoothOrders.orders M))) :
    ((tower M).D.coord i (root p ^ n)).natAbs ≤ 1 :=
  ((root_monomial p).pow n).height i


variable {a b : ℕ}

def Height (l : List Order) (x : (A l).E) (a : ℕ) :=
  ∀ i, ((A l).D.coord i x).natAbs ≤ a

theorem Height.weaken (h : Height l x a) (le : a ≤ b) : Height l x b :=
  fun i => (h i).trans le

theorem Height.zero (l : List Order) (b : ℕ) : Height l 0 b := by
  intro i
  rw [coord_zero]
  exact Nat.zero_le _

theorem Height.add (hx : Height l x a) (hy : Height l y b) : Height l (x+y) (a+b) := by
  intro i
  rw [(A l).D.add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hx i) (hy i))

theorem Height.sum {I : Type} (s : List I) (f : I → (A l).E) (h : ∀ i, Height l (f i) a) :
    Height l (total s f) (s.length*a) := by
  induction s with
  | nil => exact Height.zero _ _
  | cons i s ih =>
    rw [total_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (h i).add ih

theorem Height.integer (hx : Height l x a) (c : ℤ) :
    Height l (x * (A l).D.embed c) (a*c.natAbs) := by
  intro i
  rw [(A l).D.linear, Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (hx i)

attribute [local instance] Lean.Grind.Semiring.natCast

theorem Height.natural (hx : Height l x a) (b : ℕ) :
    Height l ((b : (A l).E)*x) (a*b) := by
  rw [Lean.Grind.CommSemiring.mul_comm,← (A l).D.embed_nat]
  exact hx.integer (b:ℤ)

theorem Height.by_basis (hy : Height l y b)
    (hb : ∀ j, Height l (x * (A l).D.base j) a) :
    Height l (x*y) (Fourier.rank l*(a*b)) := by
  let D := (A l).D
  have expand : y = total (List.finRange (Fourier.rank l)) (fun j =>
      D.base j * D.embed (D.coord j y)) := (D.expand y).symm
  rw [expand,through_total _ _ (fun z => x*z) (Lean.Grind.Semiring.left_distrib _)]
  refine (Height.sum (a := a*b) _ _ ?_).weaken (by rw [List.length_finRange])
  intro j
  rw [← Lean.Grind.Semiring.mul_assoc]
  exact ((hb j).integer _).weaken (Nat.mul_le_mul_left _ (hy j))

theorem Monomial.times (hx : Monomial l x) (hy : Height l y b) :
    Height l (x*y) (Fourier.rank l*b) := by
  simpa only [one_mul] using hy.by_basis (x := x) (a := 1)
    (fun j => ((hx.mul (basis l j)).height))

/-- General multiplication costs at most twice the logarithm of the
rank in additional coordinate bits. -/
theorem Height.mul (hx : Height l x a) (hy : Height l y b) :
    Height l (x*y) (Fourier.rank l*(Fourier.rank l*a*b)) := by
  apply hy.by_basis
  intro j
  rw [Lean.Grind.CommSemiring.mul_comm]
  exact (basis _ _).times hx

theorem product_bits (hm : 0 < M) {i j k : ℕ} (hm' : M ≤ 2^k)
    {u v : E M} (x : Height (SmoothOrders.orders M) u (2^i))
    (y : Height (SmoothOrders.orders M) v (2^j)) :
    Height (SmoothOrders.orders M) (u*v) (2^(i+j+2*k)) := by
  have le := (rank_bound hm).trans hm'
  refine (x.mul y).weaken ((Nat.mul_le_mul le
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ le))).trans ?_)
  rw [show i+j+2*k = k+(k+i+j) by omega,pow_add,pow_add,pow_add]


open SmoothOrders (orders)
open IntegralLayers

def Bounds (p : Part M) (x : Fin p.size → E M) (a : ℕ) :=
  ∀ i, Height (orders M) (x i) a

theorem fourier_scale (hm : 0 < M) (p : Part M) {x : Fin p.size → E M}
    (hx : Bounds p x a) {b : ℕ} (le : b ≤ M) (i : Fin p.size) :
    Height (orders M) ((b : E M)*Fourier.F (root p) x i) (M^3*a) := by
  have len := Nat.le_of_dvd hm (divides hm p)
  have step (j : Fin p.size) : Height (orders M) (Fourier.entry (root p) i j * x j) (M*a) :=
    (((root_monomial p).pow _).times (hx j)).weaken (Nat.mul_le_mul_right _ (rank_bound hm))
  have h := (Height.sum (List.finRange _) _ step).natural b
  rw [List.length_finRange] at h
  refine h.weaken ((Nat.mul_le_mul (Nat.mul_le_mul_right _ len) le).trans ?_)
  exact le_of_eq (by ring)

theorem up (hm : 0 < M) (p : Part M) {x : Fin p.size → E M} (hx : Bounds p x a) :
    Bounds p ((lift hm p).up x) (M^3*a) :=
  fun i => fourier_scale hm p hx le_rfl i

theorem down (hm : 0 < M) (p : Part M) {x : Fin p.size → E M} (hx : Bounds p x a) :
    Bounds p ((lift hm p).down x) (M^3*a) :=
  fun i => fourier_scale hm p hx (Nat.div_le_self _ _) (Fourier.J i)

theorem iterates (hm : 0 < M) (p : Part M) (m : ℕ)
    {x : Fin p.size → E M} (hx : Bounds p x a) :
    Bounds p ((lift hm p).forward m x) ((M^3)^m*a) ∧
    Bounds p ((lift hm p).backward m x) ((M^3)^m*a) := by
  induction m generalizing a x with
  | zero => rw [pow_zero,one_mul]; exact ⟨hx,hx⟩
  | succ m ih =>
    constructor
    · rw [pow_succ',mul_assoc]
      exact up hm p (ih hx).1
    · rw [pow_succ,mul_assoc]
      exact (ih (down hm p hx)).2

/-- Explicit coefficient bound for the integral lifts of both signed
powers. It includes padding the clearing exponent to the common H. -/
theorem cleared_height (hm : 0 < M) (p : Part M) {m H : ℕ}
    (neg : Bool) (le : m ≤ H) (i j : Fin p.size) :
    Height (orders M) (((lift hm p).entry neg le i j).cleared) (M^(3*H)) := by
  have start : Bounds p (Layer.delta j) 1 := by
    intro t
    rw [Layer.delta]
    split
    · exact (one _).height
    · exact Height.zero _ _
  have pair := iterates hm p m start
  rw [mul_one] at pair
  have bound {z : E M} (h : Height (orders M) z ((M^3)^m)) :
      Height (orders M) ((M : E M)^(H-m)*z) (M^(3*H)) := by
    rw [← Lean.Grind.Semiring.natCast_pow]
    refine (h.natural _).weaken ?_
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right hm (by omega)
  cases neg
  · exact bound (pair.1 i)
  · exact bound (pair.2 i)

theorem cleared_bits (hm : 0 < M) {k : ℕ} (size : M ≤ 2^k)
    (p : Part M) {m H : ℕ} (neg : Bool) (le : m ≤ H) (i j : Fin p.size) :
    Height (orders M) (((lift hm p).entry neg le i j).cleared) (2^(k*(3*H))) := by
  rw [pow_mul]
  exact (cleared_height hm p neg le i j).weaken (Nat.pow_le_pow_left size _)


variable {S : Type} {P : ℕ}

def EdgeBits (M b : ℕ) (f : Layer.Step (E M) S P) :=
  ∀ i, ∀ e ∈ (f i).main :: (f i).extra, Height (orders M) e.2 (2^b)

private theorem row_sum {g : S → E M} {k b i : ℕ} (hm : 0 < M) (size : M ≤ 2^k)
    (bits : ∀ j, Height (orders M) (g j) (2^i))
    (s : List (S × E M)) (h : ∀ e ∈ s, Height (orders M) e.2 (2^b)) :
    Height (orders M) (total s (Layer.Row.read g)) (s.length*2^(b+i+2*k)) := by
  induction s with
  | nil => exact Height.zero _ _
  | cons t s ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (product_bits hm size (h t List.mem_cons_self) (bits t.1)).add
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem apply_bits {g : S → E M} {k b i u : ℕ} (hm : 0 < M) (size : M ≤ 2^k)
    (fan : P+1 ≤ 2^u) (bits : ∀ j, Height (orders M) (g j) (2^i))
    (f : Layer.Step (E M) S P) (h : EdgeBits M b f) (j : S) :
    Height (orders M) (Layer.applyStep f g j) (2^(i+(b+u+2*k))) := by
  refine (row_sum hm size bits _ (h j)).weaken ?_
  rw [List.length_cons,show i+(b+u+2*k) = u+(b+i+2*k) by omega,pow_add _ u]
  exact Nat.mul_le_mul_right _ ((Nat.succ_le_succ (f j).fit).trans fan)

/-- Every prefix pays only an additive number of bits per layer. -/
theorem prefix_bits {g : S → E M} {k b i u : ℕ} (hm : 0 < M) (size : M ≤ 2^k)
    (fan : P+1 ≤ 2^u) (bits : ∀ j, Height (orders M) (g j) (2^i))
    (fs : List (Layer.Step (E M) S P)) (h : ∀ f ∈ fs, EdgeBits M b f)
    (t : ℕ) (j : S) :
    Height (orders M) (Layer.run (fs.take t) g j) (2^(i+t*(b+u+2*k))) := by
  induction t generalizing fs i g with
  | zero => rw [zero_mul,add_zero]; exact bits _
  | succ t ih =>
    cases fs with
    | nil =>
      exact (bits j).weaken (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    | cons f fs =>
      rw [Nat.succ_mul,add_comm (t*_ : ℕ),← add_assoc]
      exact ih (apply_bits hm size fan bits f (h f List.mem_cons_self))
        fs (fun v hv => h v (List.mem_cons_of_mem f hv))

theorem tower_product (M : ℕ) (i j k : Fin (Fourier.rank (orders M))) :
    ((tower M).D.coord i ((tower M).D.base j * (tower M).D.base k)).natAbs ≤ 1 :=
  structure_constant i j k

theorem tower_one (M : ℕ) (i : Fin (Fourier.rank (orders M))) :
    ((tower M).D.coord i 1).natAbs ≤ 1 := (one _).height i

end
end ThinMatmul.IntegralAlgebra
