import ThinMatmul.PackedFourierChain

/-! Fourier rank of the initial polynomial factors. The root can be
on any leg. The unused tail of each common reservation is zero. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor
open MultiState (Config Shape Leg scheduled)
open BatchRestriction (axes)
open Panel (total total_map total_congr total_fin through_total total_zero)
open Interpolate (prod prod_mul sum_flatMap)
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {s C : Nat}

structure Transform (K : Type u) [CommRing K] (C : Nat) where
  n : Nat
  cap : n ≤ C
  root : K
  inv : K
  principal : Fourier.Principal n root
  unit : inv * (n:K) = 1

namespace Transform
variable (q : Transform K C)

def weight (p : Shape) (side : Leg) (k j : Nat) : K :=
  if h : j < q.n then
    if side = p.output then backward q.root q.inv k (⟨j,h⟩ : Fin q.n)
    else forward q.root k (⟨j,h⟩ : Fin q.n)
  else 0

theorem sum (p : Shape) (large : p.need ≤ q.n)
    (x y z : Nat) (hx : x < p.x) (hy : y < p.y) (hz : z < p.z) :
    total (List.range C) (fun j =>
      q.weight p .x x j * q.weight p .y y j * q.weight p .z z j) =
    if p.ok x y z then 1 else 0 := by
  let f := fun j => q.weight p .x x j * q.weight p .y y j * q.weight p .z z j
  have eq : total (List.range C) f = total (List.finRange q.n) (fun j => f j.val) := by
    have e := Nat.add_sub_of_le q.cap
    conv => lhs; arg 1; rw [← e,List.range_add]
    rw [Panel.total_append,total_map,total_fin q.n f]
    have h (j : Nat) : f (q.n+j) = 0 := by
      simp [f,weight,show ¬ q.n+j < q.n by omega,Semiring.mul_zero]
    simp only [h,total_zero,Semiring.add_zero]
  refine eq.trans ?_
  cases p with
  | mk a b c o =>
    cases o
    · refine Eq.trans ?_ (monomial q.principal q.unit y z x (by simp [Shape.need] at *; omega))
      apply total_congr
      intro i _
      simp [f,weight,i.isLt]
      grind
    · refine Eq.trans ?_ (monomial q.principal q.unit z x y (by simp [Shape.need] at *; omega))
      apply total_congr
      intro i _
      simp [f,weight,i.isLt]
      grind
    · refine Eq.trans ?_ (monomial q.principal q.unit x y z (by simp [Shape.need] at *; omega))
      apply total_congr
      intro i _
      simp [f,weight,i.isLt]

end Transform

private theorem axes_factor (L : Fin s → Nat) (f : Fin s → Nat → K) :
    total (axes s L) (fun w => prod (fun i => f i (w i))) =
      prod (fun i => total (List.range (L i)) (f i)) := by
  induction s with
  | zero => simp [axes,prod,Semiring.add_zero]
  | succ s ih =>
    rw [axes,sum_flatMap]
    let rest := fun i : Fin s => f i.succ
    let lens := fun i : Fin s => L i.succ
    let r := prod (fun i => total (List.range (lens i)) (rest i))
    have eq : prod (fun i => total (List.range (L i)) (f i)) =
        total (List.range (L 0)) (f 0) * r := by
      unfold prod
      rw [List.ofFn_succ]; rfl
    rw [eq,through_total _ _ (fun x => x*r) (fun a b => Semiring.right_distrib a b r)]
    apply total_congr
    intro a _
    rw [total_map]
    unfold r
    rw [← ih lens rest,through_total _ _ (fun x => f 0 a*x) (Semiring.left_distrib _)]
    apply total_congr
    intro w _
    simp [prod,List.ofFn_succ,rest]

variable (G : Config s) (q : Fin s → Transform K C)

def linear (side : Leg) (x j : Fin s → Nat) : K :=
  prod (fun i => (q i).weight (G.factors i) side (x i) (j i))

theorem linear_sum (large : ∀ i, (G.factors i).need ≤ (q i).n)
    (x y z : Fin s → Nat)
    (hx : ∀ i, x i < (G.factors i).x)
    (hy : ∀ i, y i < (G.factors i).y)
    (hz : ∀ i, z i < (G.factors i).z) :
    total (axes s (fun _ => C))
      (fun j => linear G q .x x j * linear G q .y y j * linear G q .z z j) =
    if ∀ i, (G.factors i).ok (x i) (y i) (z i) then 1 else 0 := by
  simp only [linear,prod_mul]
  rw [axes_factor (fun _ => C) (fun i j => (q i).weight (G.factors i) .x (x i) j *
    (q i).weight (G.factors i) .y (y i) j * (q i).weight (G.factors i) .z (z i) j)]
  refine Eq.trans ?_ (MultiState.indicator_prod (fun i => (G.factors i).ok (x i) (y i) (z i)))
  apply congrArg prod
  funext i
  exact (q i).sum _ (large i) _ _ _ (hx i) (hy i) (hz i)

def left (x : G.X) (u : G.Wire) : K :=
  if x.1 = u.1.1 ∧ x.2.1 = u.1.2.1 ∧ x.2.2.1 = u.1.2.2.2 then
    linear G q .x x.2.2.2 u.2 else 0

def right (y : G.Y) (u : G.Wire) : K :=
  if y.1 = u.1.1 ∧ y.2.1 = u.1.2.2.1 ∧ y.2.2.1 = u.1.2.1 then
    linear G q .y y.2.2.2 u.2 else 0

def out (z : G.Z) (u : G.Wire) : K :=
  if z.1 = u.1.1 ∧ z.2.1 = u.1.2.2.2 ∧ z.2.2.1 = u.1.2.2.1 then
    linear G q .z z.2.2.2 u.2 else 0

theorem product (x : G.X) (y : G.Y) (z : G.Z) (u : G.Point) (j : Fin s → Nat) :
    left G q x (u,j) * right G q y (u,j) * out G q z (u,j) =
      if G.coord x y z = u then
        if (x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.2.1) ∧
          (x.2.1 = y.2.2.1 ∧ z.2.1 = x.2.2.1) then
          linear G q .x x.2.2.2 j * linear G q .y y.2.2.2 j * linear G q .z z.2.2.2 j
        else 0
      else 0 := by
  simp only [left,right,out,Config.coord,Prod.ext_iff]
  grind

private theorem outside {X : Type} (l : List X) (P : Prop) [Decidable P] (f : X → K) :
    total l (fun i => if P then f i else 0) = if P then total l f else 0 := by
  by_cases e : P <;> simp [e,total_zero]

def initial (large : ∀ i, (G.factors i).need ≤ (q i).n) :
    Rank (G.tensor K) where
  Wire := G.Wire
  eq := inferInstance
  wires := G.wires (fun _ => C)
  distinct := G.wires_nd _
  formula := ⟨⟨left G q,right G q,out G q⟩,by
    intro x hx y hy z hz
    change G.X at x
    change G.Y at y
    change G.Z at z
    refine Eq.trans (diag_form _ (G.wires_nd _) (left G q x) (right G q y) (out G q z)) ?_
    rw [Config.wires,pair_sum]
    change total G.points (fun u => total (axes s (fun _ => C)) (fun j =>
      left G q x (u,j) * right G q y (u,j) * out G q z (u,j))) =
        if G.good x y z then 1 else 0
    simp only [product,outside]
    rw [BatchRestriction.select _ G.points_nd _ (G.points_all _),
      linear_sum G q large _ _ _ (MultiState.scheduled.mp hx)
        (MultiState.scheduled.mp hy) (MultiState.scheduled.mp hz)]
    unfold Config.good
    split <;> simp_all⟩

theorem initial_terms (large : ∀ i, (G.factors i).need ≤ (q i).n) :
    (initial G q large).terms = G.copies * G.xy * G.yz * G.zx * C^s :=
  (G.wires_size (fun _ => C)).trans
    (by rw [← Interpolate.asList,List.map_const',List.length_finRange,List.prod_replicate_nat])

end ThinMatmul.PackedFourier
