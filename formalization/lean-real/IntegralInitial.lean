import IntegralPackedChain
import GradeLaw
import ThinMatmul.PackedFourierXInput
import ThinMatmul.BlockVarianceSlots
import ThinMatmul.BlockVarianceGroups
import ThinMatmul.SingleRunSpare

/-! Sparse Fourier steps on the first input. The tensor shears
use the same prime-power matrices in the localization as the integral
lift. Each step clears one common power, even on an idle wire. -/
namespace ThinMatmul.IntegralAlgebra.Initial
open SpareCopies Layer SmoothOrders IntegralLayers
open GradedMoments BudgetTransfer WindowPower
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n h d τ P C w : ℕ} {hm : 0 < m}

def steps (hm : 0 < m) (h : ℕ) (l : List (SpareCopies.Factor (K hm))) (s : Support l P) :=
  PackedFourier.X.compile (extension hm).h (m : E m) h
    (Program.steps (blocks (fieldBias (A:=ℝ)) h 1 l s))

def intervals (h : ℕ) (l : List (SpareCopies.Factor (K hm))) (s : Support l P)
    (ht : 0 < τ) :=
  PackedFourier.X.bands (blocks (fieldBias (A:=ℝ)) h 1 l s) ht

def Integral (hm : 0 < m) (l : List (SpareCopies.Factor (K hm))) :=
  ∀ a ∈ l, Nonempty (Lift (extension hm).h (m : E m) a.A)

variable (l : List (SpareCopies.Factor (K hm))) (s : Support l P) (ok : Integral hm l)
  (ht : 0 < τ)

theorem depth :
    (steps hm h l s).length = 6*l.length+2 ∧
    IntegralLayers.exponent (steps hm h l s) = (6*l.length+2)*h := by
  unfold steps
  rw [(PackedFourier.X.count ..).1,(PackedFourier.X.count ..).2,blocks_depth]
  exact ⟨rfl,rfl⟩

include ok in
theorem raw_eq :
    raw (steps hm h l s) = Program.steps (blocks (fieldBias (A:=ℝ)) h 1 l s) :=
  PackedFourier.X.raw_eq (PackedFourier.X.blocks_clear _ h _ _ ok)

include ok in
theorem correct :
    Layer.run (raw (steps hm h l s)) = layers h 1 l := by
  rw [raw_eq l s ok]
  exact run_blocks ..

include ok in
theorem valid :
    Covered (raw (steps hm h l s)) (intervals h l s ht) ∧
    (∀ b ∈ intervals h l s ht, b.hi ≤ (steps hm h l s).length) ∧
    budget (intervals h l s ht) = 8*τ := by
  rw [raw_eq l s ok,(depth l s).1]
  refine ⟨PackedFourier.X.covered ..,?_,PackedFourier.X.budget_eq ..⟩
  intro b hb
  simpa only [blocks_depth] using PackedFourier.X.deadline _ ht b hb

private theorem variance_le (ds : List (Digit ℝ)) :
    variance (ds.map Digit.bit) ≤ (ds.length : ℝ) := by
  induction ds with
  | nil => simp [variance]
  | cons b ds ih =>
    simp only [variance,List.map_cons,List.sum_cons,List.length_cons,
      Nat.cast_add,Nat.cast_one,Bit.var] at *
    nlinarith [sq_nonneg (2*b.bit.p-1)]

theorem grades (few : l.length ≤ n^C) (small : l.length ≤ d*τ^2)
    (b : Band (cells (h+1) l) ℝ) (hb : b ∈ intervals h l s ht) :
    GradeLaw n d C b (Layout.cellSchedule h l).entries := by
  obtain ⟨eq,zero|⟨ds,len,law⟩⟩ := PackedFourier.X.grade_cases ht _ _ _ _ hb
  · exact .zero _ fun i _ => zero i
  · apply GradeLaw.array _ ds (len.trans_le few) _ (List.Perm.of_eq law)
    rw [eq]
    exact (variance_le ds).trans (by exact_mod_cast len.trans_le small)

section Transform
variable (hm : 0 < m) (hw : 0 < w) (dv : w ∣ m)

theorem permitted : Integral hm (Fourier.factors (digits hm hw dv)) := by
  intro a ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨p,rfl⟩ := ((digits_spec hm hw dv).2.2.2 t ht).2
  exact ⟨lift hm p⟩

theorem part_size {ι : Type} [Fintype ι] {q H : ℕ} {L W : ι → ℕ}
    (R : Reserved n H L q m W) (p : Part m) :
    p.size ≤ n^4*(n^26+2) := by
  apply (Nat.pow_le_pow_right p.q.prime_pos p.le).trans
  obtain ⟨u,_,eq⟩ := List.mem_map.mp p.chosen
  rw [← eq]
  have hu := Nat.mem_primeFactors.mp u.property
  exact R.2.2.2.2.2.2 u.val hu.1

def support {ι : Type} [Fintype ι] {q H : ℕ} {L W : ι → ℕ}
    (R : Reserved n H L q m W) :
    Support (Fourier.factors (digits hm hw dv)) (n^4*(n^26+2)) where
  eq _ _ := Classical.typeDecidableEq _
  size a ha := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,rfl⟩ := ((digits_spec hm hw dv).2.2.2 t ht).2
    simpa only [digit,Fourier.Digit.factor,Fourier.factor,Schedule.size_fin]
      using part_size R p

theorem run (s : Support (Fourier.factors (digits hm hw dv)) P)
    (v : Vec (K hm) (cells h (Fourier.factors (digits hm hw dv)))) :
    let ds := digits hm hw dv
    let t := Fourier.factors ds
    let y := Layer.run (raw (steps hm h t s)) (axes (padding h) t v)
    (∀ j i, readCopy (h+1) t (widen h (SpareCopies.digits t) j) y (Fourier.encode ds i) =
      Fourier.F (Fourier.root ds) (readCopy h t j v ∘ Fourier.encode ds) i) ∧
    (∀ j, spare h (SpareCopies.digits t) j → readCopy (h+1) t j y = (fun _ => 0)) := by
  dsimp only
  rw [correct _ s (permitted hm hw dv)]
  exact IntegralAlgebra.run hm hw dv v
def inverse : Coeff (extension hm).h (m:E m) 1 := by
  refine ⟨(extension hm).c*((m/w:ℕ):K hm),((m/w:ℕ):E m),?_⟩
  rw [FourierPower.cast,Lean.Grind.Semiring.pow_one,FourierPower.cast,
    ← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (m:K hm),
    unit,Lean.Grind.Semiring.one_mul]

end Transform

section Roots
open Population (ell r)
open PackedFourier.X
open SingleRun.Spare (reserved)
variable {H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

theorem fit_order :
    2^n ≤ (rootTransform R).n ∧ (rootTransform R).n ≤ reservation n (2^n) ∧
      (rootTransform R).n ∣ m :=
  cap_order R (.inl (by simp [needed]))

theorem pos_order : 0 < (rootTransform R).n := lt_of_lt_of_le (Nat.two_pow_pos _) (fit_order R).1

def roots := digits R.1 (pos_order R) (fit_order R).2.2

theorem size_roots : (roots R).length ≤ n+1 := by
  rw [roots,(digits_spec ..).2.2.1]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  apply (cardinal_power _ (pos_order R)).trans
  refine (fit_order R).2.1.trans ?_
  rw [reservation,pow_succ 2 n]
  have := Nat.div_le_self (2^n) (n^20)
  omega

def rows (t : ℕ) := bundle (roots R) t

theorem rows_size (t : ℕ) : (rows R t).length = t*(roots R).length :=
  bundle_length ..

def width (n : ℕ) := n^4*(n^26+2)
def radius (n : ℕ) := 2^(12*ell n)
def reserve (n d : ℕ) := d*(r n*ell n)

def size (t : ℕ) : Support (rows R t) (width n) where
  eq _ _ := Classical.typeDecidableEq _
  size _ ha := (support R.1 (pos_order R) (fit_order R).2.2 R).size _ (bundle_mem _ ha)

theorem integral_rows (t : ℕ) : Integral R.1 (rows R t) :=
  fun _ ha => permitted R.1 (pos_order R) (fit_order R).2.2 _ (bundle_mem _ ha)

def normalizer := inverse R.1 (w:=(rootTransform R).n)

def execute (t : ℕ) :=
  normalize (fieldBias (A:=ℝ)) (radius n) (rows R t) (size R t) (normalizer R) t

def gradesFor (t : ℕ) :=
  bands (scaled (fieldBias (A:=ℝ)) (radius n) (rows R t) (size R t) (normalizer R) t)
    (Population.ell_pos n)

theorem length (t : ℕ) :
    (execute R t).length = 6*(t*(roots R).length)+3 ∧
    exponent (execute R t) = (6*(t*(roots R).length)+2)*radius n+t := by
  rw [← rows_size]
  exact scale_cost ..

theorem grades_valid (t : ℕ) :
    Covered (raw (execute R t)) (gradesFor R t) ∧
    (∀ b ∈ gradesFor R t, b.hi ≤ (raw (execute R t)).length) ∧
    budget (gradesFor R t) = 9*ell n :=
  scale_valid _ _ _ _ _ _ (integral_rows R t) (Population.ell_pos n)

theorem graded (t : ℕ) (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2)
    (b : Band (cells (radius n+1) (rows R t)) ℝ) (hb : b ∈ gradesFor R t) :
    GradeLaw n d 7 b (Layout.cellSchedule (radius n) (rows R t)).entries := by
  have small : (rows R t).length ≤ d*ell n^2 := by
    rw [rows_size]
    exact (Nat.mul_le_mul_left _ (size_roots R)).trans fit
  have few : (rows R t).length ≤ n^7 := by
    have he := Population.ell_small (n:=n) (by omega)
    exact small.trans ((Nat.mul_le_mul hu (Nat.pow_le_pow_left (by omega : ell n ≤ n) 2)).trans_eq
      (pow_add n 5 2).symm)
  obtain ⟨eq,zero|⟨ds,len,law⟩⟩ := scale_grade _ _ _ _ _ _ (Population.ell_pos n) hb
  · exact .zero _ fun i _ => zero i
  · apply GradeLaw.array _ ds (len.trans_le few) _ (List.Perm.of_eq law)
    rw [eq]
    exact (variance_le ds).trans (by exact_mod_cast len.trans_le small)

theorem room {t : ℕ} (fit : t*(n+1) ≤ d*ell n^2) :
    SpareCopies.digits (rows R t) ≤ reserve n d := by
  rw [digits_eq,rows_size,reserve]
  apply (Nat.mul_le_mul_left _ (size_roots R)).trans
  apply fit.trans
  rw [pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (SingleRun.ell_le_r _))

theorem order : (rootTransform R).n = Fourier.modulus (roots R) :=
  (digits_spec R.1 (pos_order R) (fit_order R).2.2).2.1.symm

theorem action {t : ℕ} (fit : t*(n+1) ≤ d*ell n^2)
    (G : MultiState.Config t) (side : ∀ i, (G.factors i).output = .x)
    (i j : Fin (reserved n d)) (x w : Fin t → ℕ) :
    let a := Nat.two_pow_pos (12*ell n)
    let v := load (roots R) a (room R fit) i x (stripe a (room R fit) j).1
    let y := Layer.run (raw (execute R t)) (axes (padding (radius n)) (rows R t) v)
    fetch (roots R) (rootTransform R) (order R) a (room R fit) j w y =
      MultiTensor.delta i j * PackedFourier.linear G (fun _ => rootTransform R) .x x w := by
  dsimp only
  unfold execute
  rw [scale_run _ _ _ _ _ _ (integral_rows R t)]
  exact chunk (roots R) (rootTransform R) (order R) rfl G side
    (Nat.two_pow_pos _) (room R fit) (digits_spec R.1 (pos_order R) (fit_order R).2.2).1 i j x w


theorem space {t : ℕ} (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2) :
    let active := (Layout.cellSchedule (radius n) (rows R t)).size
    let suffix := (radius n)^(reserve n d - SpareCopies.digits (rows R t))
    n^6 * (active*suffix) ≤ (n^6+2)*(reserved n d * (reservation n (2^n))^t) := by
  have size : reserve n d ≤ n^6 :=
    (Nat.mul_le_mul hu (BlockVariance.parameters hn).2.2).trans_eq (pow_succ n 5).symm
  have pay := BlockVariance.padded_copies (by omega : 2 ≤ n) (Population.ell_lower n) size
    (room R fit)
  rw [digits_eq,rows_size] at pay
  dsimp only
  rw [digits_eq,rows_size,rows,size_bundle,← order]
  refine le_trans ?_ (Nat.mul_le_mul_left (n^6+2)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (fit_order R).2.1 _)))
  rw [← mul_assoc (n^6+2)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ pay)
  change n^6 * ((radius n + 1)^(t*(roots R).length)*(rootTransform R).n^t *
      (radius n)^(reserve n d-t*(roots R).length)) ≤
    n^6 * ((radius n + 1)^(t*(roots R).length)*(radius n)^(reserve n d-t*(roots R).length)) *
      (rootTransform R).n^t
  exact le_of_eq (by rw [mul_right_comm ((radius n + 1)^_),mul_assoc (n^6)])

def capacity (n d : ℕ) := d*ell n^2/(n+1)

def pieces (n d : ℕ) := BlockVariance.parts (capacity n d) (List.finRange (2*d))

theorem capacity_pos (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) : 0 < capacity n d := by
  have hσ : 2 ≤ r n*ell n := (BlockVariance.parameters hn).1
  rw [Nat.mul_assoc] at hd
  have hd' := (Nat.mul_le_mul_left n hσ).trans hd
  exact Nat.div_pos ((show n+1 ≤ d by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos
    (Population.ell_pos _)))) (Nat.succ_pos _)

theorem short (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d)
    (a : List (Fin (2*d))) (ha : a ∈ pieces n d) :
    a.length*(n+1) ≤ d*ell n^2 :=
  (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp
    (BlockVariance.parts_short (capacity_pos hn hd) _ _ ha)

theorem flat (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) :
    (pieces n d).flatten = List.finRange (2*d) :=
  BlockVariance.parts_flat (capacity_pos hn hd) _

theorem count (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) :
    (pieces n d).length * ell n^2 ≤ 10*n := by
  let v := capacity n d
  let k := (pieces n d).length
  have hv : 0 < v := capacity_pos hn hd
  have a : k*v ≤ 2*d+v := by
    simpa only [List.length_finRange,k,pieces,v] using
      BlockVariance.parts_count hv (List.finRange (2*d))
  have b : v*(n+1) ≤ d*ell n^2 := Nat.div_mul_le_self _ _
  have c : d*ell n^2 ≤ 2*(v*(n+1)) := by
    have hh := Nat.div_add_mod (d*ell n^2) (n+1)
    have hz := Nat.mod_lt (d*ell n^2) (show 0 < n+1 by omega)
    change (n+1)*v + _ = _ at hh
    rw [mul_comm (n+1) v] at hh
    have := Nat.le_mul_of_pos_left (n+1) hv
    omega
  have pos : 0 < d := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by omega : 0 < n)
    (Population.mesh_size (n:=n) (by omega)).1) (Population.ell_pos n)) hd
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    k*ell n^2*d = k*(d*ell n^2) := by ac_rfl
    _ ≤ k*(2*(v*(n+1))) := Nat.mul_le_mul_left _ c
    _ = 2*(k*v)*(n+1) := by ac_rfl
    _ ≤ 2*(2*d+v)*(n+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)
    _ = 4*d*(n+1)+2*(v*(n+1)) := by ring
    _ ≤ 4*d*(2*n)+2*(d*n) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (by omega))
      (Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _ (by
        have := BlockVariance.logarithm hn
        omega))))
    _ = 10*n*d := by ring

theorem budget_total (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) :
    ((pieces n d).map (fun a => budget (gradesFor R a.length))).sum * ell n ≤ 90*n := by
  have e (a : List (Fin (2*d))) : budget (gradesFor R a.length) = 9*ell n :=
    (grades_valid R a.length).2.2
  simp only [e,List.map_const',List.sum_replicate_nat]
  calc
    _ = 9*((pieces n d).length * ell n^2) := by ring
    _ ≤ 9*(10*n) := Nat.mul_le_mul_left _ (count hn hd)
    _ = 90*n := by ring


theorem costs (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) :
    ((pieces n d).map (fun a => (execute R a.length).length)).sum ≤ 54*n*d ∧
    ((pieces n d).map (fun a => exponent (execute R a.length))).sum ≤ 56*n*d*radius n := by
  let f := (roots R).length
  have eq (l : List (List (Fin (2*d)))) :
      (l.map (fun a => (execute R a.length).length)).sum = 6*l.flatten.length*f+3*l.length ∧
      (l.map (fun a => exponent (execute R a.length))).sum =
        (6*l.flatten.length*f+2*l.length)*radius n+l.flatten.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,
        List.length_cons,ih.1,ih.2,(length R a.length).1,(length R a.length).2,f]
      constructor <;> ring
  obtain ⟨a,b⟩ := eq (pieces n d)
  rw [a,b,flat hn hd,List.length_finRange]
  have nd : 1 ≤ d := le_trans (by omega : 1 ≤ n)
    ((Nat.le_mul_of_pos_right _ (Population.mesh_size (n:=n) (by omega)).1).trans
      ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans hd))
  have c : (pieces n d).length ≤ 10*n*d :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Population.ell_pos n) : 0 < ell n^2)).trans
      ((count hn hd).trans (Nat.le_mul_of_pos_right _ nd))
  have x : 6*(2*d)*f ≤ 24*n*d := calc
    _ ≤ 6*(2*d)*(2*n) := Nat.mul_le_mul_left _ ((size_roots R).trans (by omega))
    _ = _ := by ring
  have y : 6*(2*d)*f+2*(pieces n d).length ≤ 54*n*d := by nlinarith
  refine ⟨by nlinarith,?_⟩
  have e : 2*d ≤ 2*n*d*radius n :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega : 0 < n))).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  apply (Nat.add_le_add (Nat.mul_le_mul_right _ y) e).trans
  exact le_of_eq (by ring)

def bundleValue (i j : Fin (reserved n d)) (x w : Fin (2*d) → ℕ)
    (a : List (Fin (2*d))) : K R.1 :=
  if fit : a.length*(n+1) ≤ d*ell n^2 then
    let h := Nat.two_pow_pos (12*ell n)
    let v := load (roots R) h (room R fit) i (x ∘ a.get) (stripe h (room R fit) j).1
    let y := Layer.run (raw (execute R a.length)) (axes (padding (radius n)) (rows R a.length) v)
    fetch (roots R) (rootTransform R) (order R) h (room R fit) j (w ∘ a.get) y
  else 0

variable (G : MultiState.Config (2*d)) (side : ∀ i, (G.factors i).output = .x)

include side in
theorem bundle_value (i j : Fin (reserved n d)) (x w : Fin (2*d) → ℕ)
    (a : List (Fin (2*d))) (fit : a.length*(n+1) ≤ d*ell n^2) :
    bundleValue R i j x w a = MultiTensor.delta i j *
      (a.map (fun k => (rootTransform R).weight (G.factors k) .x (x k) (w k))).prod := by
  let H : MultiState.Config a.length := ⟨1,1,1,1,G.factors ∘ a.get⟩
  rw [bundleValue,dite_eq_left fit]
  refine (action R fit H (fun k => side (a.get k)) i j (x ∘ a.get) (w ∘ a.get)).trans ?_
  let f := fun k => (rootTransform R).weight (G.factors k) .x (x k) (w k)
  change MultiTensor.delta i j * (List.ofFn (f ∘ a.get)).prod = _
  rw [← List.map_ofFn,show List.ofFn a.get = a from List.ofFn_getElem]

include side in
theorem linear (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (j : Fin (reserved n d))
    (x w : Fin (2*d) → ℕ) :
    ((pieces n d).map (bundleValue R j j x w)).prod =
      PackedFourier.linear G (fun _ => rootTransform R) .x x w := by
  let f := fun k => (rootTransform R).weight (G.factors k) .x (x k) (w k)
  have e (l : List (List (Fin (2*d)))) (ok : ∀ a ∈ l, a.length*(n+1) ≤ d*ell n^2) :
      (l.map (bundleValue R j j x w)).prod = (l.flatten.map f).prod := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.prod_cons,bundle_value R G side _ _ _ _ _ (ok a List.mem_cons_self),
        ih (fun z h => ok z (List.mem_cons_of_mem _ h)), List.flatten_cons,List.map_append]
      have append (u v : List (K R.1)) : (u ++ v).prod = u.prod * v.prod := by
        induction u with
        | nil => exact (Lean.Grind.Semiring.one_mul _).symm
        | cons z u ih => rw [List.cons_append,List.prod_cons,List.prod_cons,ih,
            Lean.Grind.Semiring.mul_assoc]
      rw [append,MultiTensor.delta,ite_eq_left rfl,Lean.Grind.Semiring.one_mul]
  rw [e _ (short hn hd),flat hn hd,Interpolate.asList]
  rfl

include side in
/-- Coefficients of the first leg, including the reserved diagonal,
for the exact rank whose wire list is used in the packed construction. -/
theorem first (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (i j : Fin (reserved n d))
    (large : ∀ k, (G.factors k).need ≤ (rootTransform R).n) (x : G.X) (u : G.Wire) :
    (if i = j ∧ x.1 = u.1.1 ∧ x.2.1 = u.1.2.1 ∧ x.2.2.1 = u.1.2.2.2 then
      ((pieces n d).map (bundleValue R i j x.2.2.2 u.2)).prod else 0) =
    MultiTensor.delta i j *
      (PackedFourier.initial G (fun _ => rootTransform R) large).formula.maps.left x u := by
  change _ = MultiTensor.delta i j * PackedFourier.left G (fun _ => rootTransform R) x u
  by_cases e : i = j
  · subst i
    simp only [linear R G side hn hd,MultiTensor.delta,ite_eq_left,Lean.Grind.Semiring.one_mul,
      PackedFourier.left,true_and]
  · simp [e,MultiTensor.delta,Lean.Grind.Semiring.zero_mul]

end Roots
end
end ThinMatmul.IntegralAlgebra.Initial
