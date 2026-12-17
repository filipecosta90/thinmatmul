import ThinMatmul.InterpolatePower
import ThinMatmul.SpareTensor

/-!
# Padded Fourier-free transforms in Appendix D of the finite formula companion

The decoder supplied by Interpolate is a two-sided inverse to the
square Vandermonde map. The second direction follows by eliminating
one evaluation point at a time, without dimension or rank machinery.
-/
namespace ThinMatmul.Layer.Vandermonde
open Lean.Grind ThinMatmul.Interpolate ThinMatmul.Panel ThinMatmul.SpareCopies
universe u
variable {K : Type u} [Field K] {P : Nat}

theorem eliminate (q x : Fin (P+1) → K) (k : Nat) :
    moment q x (k+1) - q 0 * moment q x k =
      moment (fun i : Fin P => q i.succ) (fun i => x i.succ * (q i.succ - q 0)) k := by
  rw [step]
  unfold moment
  rw [List.finRange_succ,total_cons,total_map]
  simp only
  grind

theorem moment_injective (q : Fin P → K) (distinct : Function.Injective q)
    (x y : Fin P → K) (eq : ∀ j < P, moment q x j = moment q y j) : x = y := by
  induction P with
  | zero => funext i; exact Fin.elim0 i
  | succ P ih =>
    let tail := fun i : Fin P => q i.succ
    let diff := fun f : Fin (P+1) → K => fun i : Fin P => f i.succ * (q i.succ - q 0)
    have inj : Function.Injective tail := fun _ _ h => Fin.succ_inj.mp (distinct h)
    have e : diff x = diff y := by
      apply ih tail inj
      intro j hj
      rw [← eliminate q x j, ← eliminate q y j, eq j (by omega), eq _ (by omega)]
    have same : (fun i : Fin P => x i.succ) = (fun i => y i.succ) := by
      funext i
      have hi : q i.succ - q 0 ≠ 0 := by
        intro h
        exact Fin.succ_ne_zero i (distinct (by grind))
      have t := congrArg (fun u => u * (q i.succ - q 0)⁻¹) (congrFun e i)
      simpa only [diff,Semiring.mul_assoc,Field.mul_inv_cancel hi,Semiring.mul_one] using t
    funext i
    refine Fin.cases ?_ (fun j => congrFun same j) i
    have z := eq 0 (by omega)
    simp only [moment,List.finRange_succ,total_cons,total_map,Semiring.pow_zero,
      Semiring.mul_one] at z
    rw [same] at z
    grind

abbrev Matrix (K : Type u) (P : Nat) := Fin P → Fin P → K

def V (q : Fin P → K) : Matrix K P := fun i j => q i ^ j.val
def D (q : Fin P → K) : Matrix K P := fun i j => decode q i.val j

def apply (M : Matrix K P) (x : Fin P → K) (i : Fin P) :=
  total (List.finRange P) fun j => M i j * x j

theorem linear (M : Matrix K P) : Linear (apply M) := by
  constructor
  · intro x y; funext i
    simp only [apply,plus,Semiring.left_distrib,total_add]
  · intro a x; funext i
    unfold apply scale
    rw [through_total _ _ (fun z => a*z) (Semiring.left_distrib a)]
    apply total_congr
    intro j _
    grind

theorem delta (i : Fin P) (x : Fin P → K) :
    total (List.finRange P) (fun j => (if i = j then (1:K) else 0) * x j) = x i := by
  refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange P) i (x i)).trans
    (ite_eq_left (List.mem_finRange i)))
  apply total_congr
  intro j _
  split
  · subst j; rw [Semiring.one_mul]
  · rw [Semiring.zero_mul]

def Inverse (M N : Matrix K P) : Prop := ∀ i j,
  total (List.finRange P) (fun k => M i k * N k j) = if i = j then 1 else 0

theorem inverse_apply (M N : Matrix K P) (h : Inverse M N) (x : Fin P → K) :
    apply M (apply N x) = x := by
  funext i
  suffices v : apply M (apply N x) i =
      total (List.finRange P) (fun j => (total (List.finRange P) fun k =>
        M i k * N k j) * x j) by
    unfold Inverse at h
    simp only [v,h,delta]
  unfold apply
  have left (j : Fin P) := through_total (List.finRange P) (fun k => N j k * x k)
    (fun y => M i j * y) (Semiring.left_distrib _)
  have right (j : Fin P) := through_total (List.finRange P) (fun k => M i k * N k j)
    (fun y => y * x j) (fun a b => Semiring.right_distrib a b _)
  simp only [left,right,Semiring.mul_assoc]
  exact exchange _ _ (fun k j => M i k * (N k j * x j))

variable (q : Fin P → K) (distinct : Function.Injective q)
include distinct

theorem DV : Inverse (D q) (V q) := by
  intro i j
  have h := vandermonde q distinct (fun k => if i.val = k then 1 else 0) j.val j.isLt
  have e : (fun k => if i.val = k then (1:K) else 0) =
      (fun k => if k = i.val then 1 else 0) := by funext k; simp [eq_comm]
  rw [e] at h
  simpa only [D,V,decode,moment,Fin.ext_iff,eq_comm (a := j.val)] using h

theorem VD : Inverse (V q) (D q) := by
  intro i j
  let f := fun k => total (List.finRange P) fun a => V q i a * D q a k
  let unit := fun k => if i = k then (1:K) else 0
  suffices h : f = unit from congrFun h j
  apply moment_injective q distinct
  intro n hn
  let b : Fin P := ⟨n,hn⟩
  change total (List.finRange P) (fun k => f k * V q k b) =
    total (List.finRange P) (fun k => unit k * V q k b)
  rw [show total (List.finRange P) (fun k => unit k * V q k b) = V q i b from
    delta i (fun k => V q k b)]
  have step (k : Fin P) := through_total (List.finRange P) (fun a => V q i a * D q a k)
    (fun z => z * V q k b) (fun a b' => Semiring.right_distrib a b' _)
  simp only [f,step,Semiring.mul_assoc]
  rw [exchange _ _ (fun k a => V q i a * (D q a k * V q k b))]
  refine Eq.trans ?_ (delta b (V q i))
  apply total_congr
  intro a _
  rw [← through_total _ (fun k => D q a k * V q k b) (fun z => V q i a * z)
    (Semiring.left_distrib _),DV q distinct]
  grind

def iso : Iso K (Fin P) where
  f := apply (V q)
  g := apply (D q)
  lf := linear _
  lg := linear _
  fg := inverse_apply _ _ (VD q distinct)
  gf := inverse_apply _ _ (DV q distinct)

end ThinMatmul.Layer.Vandermonde
