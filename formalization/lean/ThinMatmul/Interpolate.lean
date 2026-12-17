import ThinMatmul.PanelIndex

/-!
# Evaluation and interpolation for one digit of Appendix D of the finite formula companion

A functional on monomials of degrees less than P is a combination of
evaluations at any P distinct points. Eliminate the first point p
by applying the smaller interpolation problem to (X-p) times the
argument. This gives an explicit inverse without a determinant or
any assumption on the characteristic.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel
universe u
variable {K : Type u} [Field K] {P m n : Nat}

def weights : (P : Nat) → (Fin P → K) → (Nat → K) → Fin P → K
  | 0, _, _ => Fin.elim0
  | r+1, q, f =>
    let c := weights r (fun i => q i.succ) (fun k => f (k+1) - q 0 * f k)
    let g := fun i => c i / (q i.succ - q 0)
    Fin.cases (f 0 - total (List.finRange r) g) g

def moment (q c : Fin P → K) (k : Nat) :=
  total (List.finRange P) (fun i => c i * q i ^ k)

theorem step (q c : Fin P → K) (p : K) (k : Nat) :
    moment q c (k+1) - p * moment q c k =
      moment q (fun i => c i * (q i - p)) k := by
  unfold moment
  rw [through_total _ _ (fun x => p*x) (Semiring.left_distrib p), ← total_sub]
  apply total_congr
  intro i _
  rw [Semiring.pow_succ]
  grind

theorem head (q : Fin (P+1) → K) (a : K) (c : Fin P → K) (k : Nat) :
    moment q (Fin.cases a c) k = a * q 0 ^ k + moment (fun i => q i.succ) c k := by
  unfold moment
  rw [List.finRange_succ,total_cons,total_map]
  simp

theorem vandermonde (q : Fin P → K) (distinct : Function.Injective q)
    (f : Nat → K) (k : Nat) (hk : k < P) : moment q (weights P q f) k = f k := by
  induction P generalizing k f with
  | zero => omega
  | succ r ih =>
    let p := q 0
    let z := fun i : Fin r => q i.succ
    let b := fun k => f (k+1) - p * f k
    let c := weights r z b
    let g := fun i => c i / (z i - p)
    have inj : Function.Injective z := fun _ _ e => Fin.succ_inj.mp (distinct e)
    have cancel : (fun i => g i * (z i - p)) = c := by
      funext i
      apply Field.div_mul_cancel
      intro e
      exact Fin.succ_ne_zero i (distinct (show z i = p by grind))
    change moment q (Fin.cases (f 0 - total (List.finRange r) g) g) k = _
    rw [head]
    change (f 0 - total (List.finRange r) g) * p ^ k + moment z g k = _
    induction k with
    | zero =>
      simp only [moment,Semiring.pow_zero,Semiring.mul_one]
      grind
    | succ k prev =>
      have e := step z g p k
      rw [cancel, show moment z c k = b k from ih z inj b k (by omega)] at e
      have := prev (by omega)
      rw [Semiring.pow_succ]
      unfold b at e
      grind

def decode (q : Fin P → K) (z : Nat) : Fin P → K :=
  weights P q (fun k => if k = z then 1 else 0)

theorem monomial (q : Fin P → K) (distinct : Function.Injective q)
    (x y z : Nat) (degree : x+y < P) :
    total (List.finRange P) (fun i => q i ^ x * q i ^ y * decode q z i) =
      if x+y = z then 1 else 0 := by
  refine Eq.trans ?_ (vandermonde q distinct (fun k => if k = z then 1 else 0) _ degree)
  apply total_congr
  intro i _
  rw [Semiring.pow_add,CommSemiring.mul_comm _ (decode q z i)]
  rfl

theorem convolution (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (x : Fin m) (y : Fin n) (z : Fin (m+n-1)) :
    total (List.finRange (m+n-1)) (fun i => q i ^ x.val * q i ^ y.val * decode q z.val i) =
      if x.val + y.val = z.val then 1 else 0 :=
  monomial q distinct _ _ _ (by omega)

end ThinMatmul.Interpolate
