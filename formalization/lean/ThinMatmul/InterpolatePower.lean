import ThinMatmul.Interpolate

/-!
# Tensor powers of the convolution restriction

The schedule includes the empty word, so j=0 gives one copy. For
positive j the same interpolation matrix is used at every digit.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.WeightedRows
universe u
variable {K : Type u} [CommRing K] {D I J : Type} {m n d P : Nat}

theorem words_inj (f : I → J) (inj : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l r h
  induction l generalizing r with
  | nil => simpa using h.symm
  | cons i l ih =>
    cases r with
    | nil => simp at h
    | cons j r =>
      obtain ⟨e,g⟩ := List.cons.inj h
      rw [inj e,ih g]

theorem ofFn_inj : Function.Injective (List.ofFn (n := d) (α := D)) := by
  intro x y e
  funext i
  have hx : i.val < (List.ofFn x).length := by simp
  have hy : i.val < (List.ofFn y).length := by simp
  have h : (List.ofFn x)[i.val] = (List.ofFn y)[i.val] := by simp [e]
  simpa using h

theorem indices_succ (alpha : Schedule D) (d : Nat) :
    indices alpha (d+1) =
    alpha.entries.flatMap (fun a => (indices alpha d).map (fun w => Fin.cases a w)) := by
  apply words_inj List.ofFn ofFn_inj
  rw [indices_roundtrip,List.map_flatMap,words,← indices_roundtrip alpha d]
  simp [List.map_map,Function.comp_def,List.ofFn_succ]

def prod (f : Fin d → K) := (List.ofFn f).prod

theorem prod_mul (f g : Fin d → K) :
    prod f * prod g = prod (fun i => f i * g i) := by
  induction d with
  | zero => simp [prod,Semiring.mul_one]
  | succ d ih =>
    unfold prod
    simp only [List.ofFn_succ,List.prod_cons]
    have := ih (fun i => f i.succ) (fun i => g i.succ)
    unfold prod at this
    rw [← this]
    grind

theorem sum_flatMap (l : List I) (f : I → List J) (x : J → K) :
    total (l.flatMap f) x = total l (fun i => total (f i) x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,total_append,total_cons,ih]

theorem factor (alpha : Schedule D) (f : Fin d → D → K) :
    total (indices alpha d) (fun w => prod (fun i => f i (w i))) =
    prod (fun i => total alpha.entries (f i)) := by
  induction d with
  | zero =>
    have one : (indices alpha 0).length = 1 := by rw [indices_size]; simp
    obtain ⟨x,e⟩ := List.length_eq_one_iff.mp one
    simp [e,prod,Semiring.add_zero]
  | succ d ih =>
    rw [indices_succ,sum_flatMap]
    let rest := fun i : Fin d => f i.succ
    let r := prod (fun i => total alpha.entries (rest i))
    have e : prod (fun i => total alpha.entries (f i)) = total alpha.entries (f 0) * r := by
      unfold prod
      rw [List.ofFn_succ]; rfl
    rw [e,through_total _ _ (fun x => x*r) (fun a b => Semiring.right_distrib a b r)]
    apply total_congr
    intro a _
    rw [total_map]
    unfold r
    rw [← ih rest,through_total _ _ (fun x => f 0 a*x) (Semiring.left_distrib _)]
    apply total_congr
    intro w _
    simp [prod,List.ofFn_succ,rest]

def digitSum (x : Word d (Fin m)) (y : Word d (Fin n)) : Word d (Fin (m+n-1)) :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

def evaluate (q : Fin P → K) (w : Word d (Fin P)) (x : Word d (Fin m)) :=
  prod (fun i => q (w i) ^ (x i).val)

def interpolate {K : Type u} [Field K] (q : Fin P → K) (z w : Word d (Fin P)) :=
  prod (fun i => decode q (z i).val (w i))

theorem prod_delta [DecidableEq D] (x y : Word d D) :
    prod (fun i => if x i = y i then (1 : K) else 0) = if x = y then 1 else 0 := by
  induction d with
  | zero =>
    have h : x = y := by funext i; exact Fin.elim0 i
    simp [prod,h]
  | succ d ih =>
    let xs := fun i : Fin d => x i.succ
    let ys := fun i : Fin d => y i.succ
    have e : x = y ↔ x 0 = y 0 ∧ xs = ys := by
      rw [funext_iff,Fin.forall_fin_succ,funext_iff]
    unfold prod
    rw [List.ofFn_succ,List.prod_cons]
    have h := ih xs ys
    unfold prod xs ys at h
    rw [h]
    simp only [e,xs,ys]
    split <;> split <;> simp_all [Semiring.zero_mul,Semiring.one_mul]

/-- The P^d independent evaluations give the exact digitwise convolution
    on tensors of lengths m and n, including characteristic two. -/
theorem power {K : Type u} [Field K] (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (x : Word d (Fin m)) (y : Word d (Fin n)) (z : Word d (Fin (m+n-1))) :
    total (indices (Schedule.fin (m+n-1)) d)
      (fun w => evaluate q w x * evaluate q w y * interpolate q z w) =
    if digitSum x y = z then 1 else 0 := by
  simp only [evaluate,interpolate,prod_mul]
  rw [factor _ (fun i a => q a ^ (x i).val * q a ^ (y i).val * decode q (z i).val a)]
  refine Eq.trans ?_ (prod_delta (digitSum x y) z)
  apply congrArg prod
  funext i
  rw [show (Schedule.fin (m+n-1)).entries = List.finRange _ by rfl,
    convolution q distinct (x i) (y i) (z i)]
  simp [digitSum,Fin.ext_iff]

end ThinMatmul.Interpolate
