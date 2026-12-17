import ThinMatmul.MultiState
import ThinMatmul.PanelTiles

/-!
# Vandermonde weights for mixed polynomial factors

Each factor has its own list of evaluation points. The linear map
on the output leg interpolates. The two remaining maps evaluate.
This choice is local to each digit.
-/

namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.BatchRestriction
open ThinMatmul.Panel (total total_congr total_map total_fin through_total)
open ThinMatmul.Interpolate (prod prod_mul sum_flatMap)
universe u
variable {K : Type u} [Field K] {s l : Nat}

def Shape.need (p : Shape) :=
  match p.output with
  | .x => p.y+p.z-1
  | .y => p.z+p.x-1
  | .z => p.x+p.y-1

def Shape.outSize (p : Shape) :=
  match p.output with
  | .x => p.x
  | .y => p.y
  | .z => p.z

def Shape.weight (p : Shape) (q : Fin l → K) (side : Leg) (k j : Nat) : K :=
  if h : j < l then
    if side = p.output then Interpolate.decode q k ⟨j,h⟩ else q ⟨j,h⟩ ^ k
  else 0

theorem Shape.sum (p : Shape) (large : p.need ≤ l) (q : Fin l → K)
    (distinct : Function.Injective q) (x y z : Nat) (hx : x < p.x) (hy : y < p.y) (hz : z < p.z) :
    total (List.range l) (fun j =>
      p.weight q .x x j * p.weight q .y y j * p.weight q .z z j) =
    if p.ok x y z then 1 else 0 := by
  rw [← total_fin l (fun j => p.weight q .x x j * p.weight q .y y j * p.weight q .z z j)]
  cases p with
  | mk a b c o =>
    cases o
    · refine Eq.trans ?_ (Interpolate.monomial q distinct y z x (by simp [need] at *; omega))
      apply total_congr
      intro i _
      simp [weight,i.isLt]
      grind
    · refine Eq.trans ?_ (Interpolate.monomial q distinct z x y (by simp [need] at *; omega))
      apply total_congr
      intro i _
      simp [weight,i.isLt]
      grind
    · refine Eq.trans ?_ (Interpolate.monomial q distinct x y z (by simp [need] at *; omega))
      apply total_congr
      intro i _
      simp [weight,i.isLt]

theorem axes_factor (L : Fin s → Nat) (f : Fin s → Nat → K) :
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

theorem prod_true (f : Fin s → Prop) [DecidablePred f] :
    prod (fun i => if f i then (1 : K) else 0) = if ∀ i, f i then 1 else 0 := by
  induction s with
  | zero => simp [prod]
  | succ s ih =>
    have h := ih (fun i : Fin s => f i.succ)
    unfold prod at *
    rw [List.ofFn_succ,List.prod_cons,h]
    simp only [Fin.forall_fin_succ]
    by_cases e : f 0 <;> simp [e,Semiring.one_mul,Semiring.zero_mul]

namespace Config
variable (G : Config s) {L : Fin s → Nat} (q : ∀ i, Fin (L i) → K)

def linear (side : Leg) (x j : Fin s → Nat) : K :=
  prod (fun i => (G.factors i).weight (q i) side (x i) (j i))

theorem linear_sum (large : ∀ i, (G.factors i).need ≤ L i)
    (distinct : ∀ i, Function.Injective (q i)) (x y z : Fin s → Nat)
    (hx : ∀ i, x i < (G.factors i).x)
    (hy : ∀ i, y i < (G.factors i).y)
    (hz : ∀ i, z i < (G.factors i).z) :
    total (axes s L) (fun j => G.linear q .x x j * G.linear q .y y j * G.linear q .z z j) =
    if ∀ i, (G.factors i).ok (x i) (y i) (z i) then 1 else 0 := by
  simp only [linear,prod_mul]
  rw [axes_factor L (fun i j => (G.factors i).weight (q i) .x (x i) j *
    (G.factors i).weight (q i) .y (y i) j * (G.factors i).weight (q i) .z (z i) j)]
  refine Eq.trans ?_ (prod_true (fun i => (G.factors i).ok (x i) (y i) (z i)))
  apply congrArg prod
  funext i
  exact (G.factors i).sum (large i) _ (distinct i) _ _ _ (hx i) (hy i) (hz i)

end Config
end ThinMatmul.MultiState
