import ThinMatmul.LayerLayout
import ThinMatmul.LayerVandermonde
import ThinMatmul.InterpolateBatch

/-!
# Products of square evaluation transforms

Each leg in the one-batch restriction uses either evaluation or
transposed interpolation. Both are square changes of coordinates
before the input crop. Here we identify arbitrary tensor entries
with the corresponding product of matrix coefficients.
-/
namespace ThinMatmul.Layer.Power
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
open ThinMatmul.SpareCopies ThinMatmul.Layer.Vandermonde
universe u
variable {K : Type u} [Field K] {P d m h : Nat}

def transpose (M : Matrix K P) : Matrix K P := fun i j => M j i

theorem inverse_transpose {M N : Matrix K P} (h : Inverse M N) :
    Inverse (transpose N) (transpose M) := by
  intro i j
  rw [show (fun k => transpose N i k * transpose M k j) =
    (fun k => M j k * N k i) by funext k; unfold transpose; grind, h j i]
  simp [eq_comm]

structure Square (K : Type u) [Field K] (P : Nat) where
  mat : Matrix K P
  rev : Matrix K P
  lr : Inverse mat rev
  rl : Inverse rev mat

def evaluation (q : Fin P → K) (distinct : Function.Injective q) : Square K P :=
  ⟨V q,D q,VD q distinct,DV q distinct⟩

def interpolation (q : Fin P → K) (distinct : Function.Injective q) : Square K P :=
  ⟨transpose (D q),transpose (V q),inverse_transpose (VD q distinct),
    inverse_transpose (DV q distinct)⟩

variable (M : Square K P)

def factor : Factor K where
  idx := Fin P
  rows := Schedule.fin P
  A := ⟨Vandermonde.apply M.mat,Vandermonde.apply M.rev,linear _,linear _,
    inverse_apply _ _ M.lr,inverse_apply _ _ M.rl⟩

def factors : Nat → List (Factor K)
  | 0 => []
  | n+1 => factor M :: factors n

theorem dimension (d : Nat) : (factors M d).length = d := by
  induction d <;> simp [factors, *]

theorem space_eq (h d : Nat) : space h (factors M d) = ((h+1)*P)^d := by
  induction d with
  | zero => simp [space,factors]
  | succ d ih => rw [factors,space,ih,Nat.pow_succ']; simp [factor]

def support (d : Nat) : Support (factors M d) P where
  eq a ha := by
    have h : a = factor M := by induction d <;> simp_all [factors] <;> grind
    subst a
    exact inferInstanceAs (DecidableEq (Fin P))
  size a ha := by
    have h : a = factor M := by induction d <;> simp_all [factors] <;> grind
    rw [h]; exact Nat.le_of_eq (Schedule.size_fin _)

def tuple : (d : Nat) → Word d (Fin P) → coords (factors M d)
  | 0, _ => ()
  | n+1, x => (x 0,tuple n (fun i => x i.succ))

def address (h : Nat) : (d : Nat) → Word d (Fin h) → addresses h (digits (factors M d))
  | 0, _ => ()
  | n+1, x => (x 0,address h n (fun i => x i.succ))

def cell (h : Nat) (j : Word d (Fin h)) (x : Word d (Fin P)) :=
  position h (factors M d) (address M h d j) (tuple M d x)

theorem formula (x : Word d (Fin P)) (v : Vec K (coords (factors M d))) :
    tensor (factors M d) v (tuple M d x) =
      total (indices (Schedule.fin P) d) fun y =>
        prod (fun i => M.mat (x i) (y i)) * v (tuple M d y) := by
  induction d with
  | zero =>
    have size : (indices (Schedule.fin P) 0).length = 1 := by rw [indices_size]; simp
    obtain ⟨z,eq⟩ := List.length_eq_one_iff.mp size
    rw [eq,total_cons,total_nil,Semiring.add_zero]
    have e : prod (fun i => M.mat (x i) (z i)) = 1 := by simp [prod]
    rw [e,Semiring.one_mul]
    rfl
  | succ d ih =>
    rw [indices_succ,sum_flatMap]
    let g := fun j : Fin P => tensor (factors M d) (fun y => v (j,y))
      (tuple M d (fun i => x i.succ))
    change total (List.finRange P) (fun j => M.mat (x 0) j * g j) = _
    apply total_congr
    intro a _
    unfold g
    rw [total_map,ih,through_total _ _ (fun y => M.mat (x 0) a * y) (Semiring.left_distrib _)]
    apply total_congr
    intro y _
    simp only [prod,List.ofFn_succ,List.prod_cons,Fin.cases_zero,Fin.cases_succ,
      Semiring.mul_assoc]
    rfl

theorem apply_eq (j : Word d (Fin h)) (x : Word d (Fin P)) (v : Vec K (cells h (factors M d))) :
    axes (active h) (factors M d) v (cell M h j x) =
      total (indices (Schedule.fin P) d) fun y =>
        prod (fun i => M.mat (x i) (y i)) * v (cell M h j y) :=
  (congrFun (active_copy (factors M d) (address M h d j) v) (tuple M d x)).trans
    (formula M x _)

theorem impulse (j : Word d (Fin h)) (x y : Word d (Fin P)) (v : Vec K (cells h (factors M d)))
    (a : K) (entry : ∀ z, v (cell M h j z) = if y = z then a else 0) :
    axes (active h) (factors M d) v (cell M h j x) =
      prod (fun i => M.mat (x i) (y i)) * a := by
  rw [apply_eq]
  refine Eq.trans ?_ ((total_delta _ (indices_nodup (Schedule.fin P) (List.nodup_finRange P) d)
    y _).trans (ite_eq_left (indices_cover _ _)))
  apply total_congr
  intro z _
  rw [entry]
  split
  · subst z; rfl
  · rw [Semiring.mul_zero]

end ThinMatmul.Layer.Power
