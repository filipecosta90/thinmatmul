import ThinMatmul.PackedFourierInitial
import ThinMatmul.FourierTensor

/-! A bundle of equal Fourier orders. The list of prime powers need
only be pairwise coprime within each root. Different roots deliberately
reuse all the same primes. The input is a reversal and the output is
one scalar multiple of the padded Fourier row. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind SpareCopies
open Fourier (Digit factors encode modulus root J)
open Interpolate (prod)
open MultiTensor (delta pick)
universe u
variable {K : Type u} [CommRing K] {C t h : Nat}

noncomputable def join (l r : List (Factor K)) : coords l → coords r → coords (l ++ r) := by
  induction l with
  | nil => exact fun _ y => y
  | cons a l ih => exact fun x y => (x.1,ih x.2 y)

noncomputable def combine (l r : List (Factor K)) : Vec K (coords l) → Vec K (coords r) →
    Vec K (coords (l ++ r)) := by
  induction l with
  | nil => exact fun x y => scale (x ()) y
  | cons a l ih => exact fun x y z => ih (fun i => x (z.1,i)) y z.2

theorem tensor_linear (l : List (Factor K)) : Linear (tensor l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih => exact kron_linear a.A.lf ih

theorem combine_at (l r : List (Factor K)) (x : Vec K (coords l)) (y : Vec K (coords r))
    (i : coords l) (j : coords r) :
    combine l r x y (join l r i j) = x i * y j := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact ih (fun k => x (i.1,k)) i.2

theorem tensor_at (l r : List (Factor K)) (x : Vec K (coords l)) (y : Vec K (coords r))
    (i : coords l) (j : coords r) :
    tensor (l++r) (combine l r x y) (join l r i j) =
      tensor l x i * tensor r y j := by
  induction l with
  | nil => exact congrFun ((tensor_linear r).mul (x ()) y) j
  | cons a l ih =>
    change a.A.f (fun b => tensor (l++r) (combine l r (fun k => x (b,k)) y)
      (join l r i.2 j)) i.1 = _
    simp only [ih]
    let v := fun b => tensor l (fun k => x (b,k)) i.2
    have e := congrFun (a.A.lf.mul (tensor r y j) v) i.1
    change a.A.f (fun b => v b * tensor r y j) i.1 = a.A.f v i.1 * tensor r y j
    rw [show (fun b => v b * tensor r y j) = scale (tensor r y j) v from
      funext (fun b => CommSemiring.mul_comm _ _),e]
    exact CommSemiring.mul_comm _ _

variable (ds : List (Digit K))

open Classical in
noncomputable def column (x : Nat) : Vec K (coords (factors ds)) :=
  if hx : x < modulus ds then delta (encode ds (J ⟨x,hx⟩)) else fun _ => 0

theorem entry (ok : Fourier.compatible ds) (c : K) (x : Nat) (j : Fin (modulus ds)) :
    c * tensor (factors ds) (column ds x) (encode ds j) = backward (root ds) c x j := by
  classical
  simp only [column,backward]
  split
  · rename_i hx
    let i : Fin (modulus ds) := J ⟨x,hx⟩
    have eq : delta (K:=K) (encode ds i) ∘ encode ds = delta i := by
      funext a
      simp [delta,(Fourier.encode_inj ds ok).eq_iff]
    rw [← Fourier.composite ds ok,eq]
    apply congrArg (c * ·)
    refine Eq.trans ?_ (pick (List.finRange _) (List.nodup_finRange _) i
      (List.mem_finRange _) (fun a => Fourier.entry (root ds) a j))
    apply Panel.total_congr
    intro a _
    rw [CommSemiring.mul_comm]
    simp only [Fourier.entry,Nat.mul_comm j.val]
  · simp [(tensor_linear _).zero,Semiring.mul_zero]

def bundle : Nat → List (Factor K)
  | 0 => []
  | t+1 => factors ds ++ bundle t

theorem bundle_length (t : Nat) : (bundle ds t).length = t*ds.length := by
  induction t with
  | zero => simp [bundle]
  | succ t ih => simp [bundle,factors,ih,Nat.succ_mul,Nat.add_comm]

theorem bundle_mem {a : Factor K} (ha : a ∈ bundle ds t) : a ∈ factors ds := by
  induction t with
  | zero => exact (List.not_mem_nil ha).elim
  | succ t ih => exact (List.mem_append.mp ha).elim id ih

noncomputable def inputs : (t : Nat) → (Fin t → Nat) → Vec K (coords (bundle ds t))
  | 0, _ => fun _ => 1
  | t+1, x => combine (factors ds) (bundle ds t) (column ds (x 0)) (inputs t (x ∘ Fin.succ))

noncomputable def index : (t : Nat) → (Fin t → Fin (modulus ds)) → coords (bundle ds t)
  | 0, _ => ()
  | t+1, j => join (factors ds) (bundle ds t) (encode ds (j 0)) (index t (j ∘ Fin.succ))

theorem transform (ok : Fourier.compatible ds) (c : K) (x : Fin t → Nat)
    (j : Fin t → Fin (modulus ds)) :
    c^t * tensor (bundle ds t) (inputs ds t x) (index ds t j) =
      prod (fun i => backward (root ds) c (x i) (j i)) := by
  induction t with
  | zero => exact (Semiring.pow_zero c ▸ Semiring.one_mul (1:K) : c^0 * (1:K) = 1)
  | succ t ih =>
    change c^(t+1) * tensor (factors ds ++ bundle ds t) (combine _ _ _ _) (join _ _ _ _) = _
    rw [tensor_at,Semiring.pow_succ]
    unfold prod
    rw [List.ofFn_succ,List.prod_cons]
    have a := entry ds ok c (x 0) (j 0)
    have b := ih (x ∘ Fin.succ) (j ∘ Fin.succ)
    simp only [prod,Function.comp_def] at b
    rw [← a,← b]
    grind


theorem prod_zero (f : Fin t → K) (i : Fin t) (e : f i = 0) : prod f = 0 := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    simp only [prod,List.ofFn_succ,List.prod_cons]
    cases i using Fin.cases with
    | zero => rw [e,Semiring.zero_mul]
    | succ i => exact (congrArg (f 0 * ·) (ih (f ∘ Fin.succ) i e)).trans (Semiring.mul_zero _)

noncomputable def layout (q : Transform K C) (ok : q.n = modulus ds)
    (j : Fin t → Nat) : Option (coords (bundle ds t)) := by
  classical
  exact if hj : ∀ i, j i < q.n
    then some (index ds t fun i => ⟨j i,ok ▸ hj i⟩)
    else none

variable (q : Transform K C) (len : q.n = modulus ds) (ζ : q.root = root ds)
    (G : MultiState.Config t) (side : ∀ i, (G.factors i).output = .x)

include ζ side in
theorem padded (ok : Fourier.compatible ds) (x j : Fin t → Nat) :
    (layout ds q len j).elim 0
      (fun k => q.inv^t * tensor (bundle ds t) (inputs ds t x) k) =
    linear G (fun _ => q) .x x j := by
  unfold layout linear
  split
  · rename_i hj
    refine (transform ds ok q.inv x fun i => ⟨j i,len ▸ hj i⟩).trans ?_
    apply congrArg prod
    funext i
    simp only [Transform.weight,hj i,dite_true,side,ite_true,ζ]
    have he (n m : Nat) (eq : n = m) (i : Nat) (hi : i < n) :
        backward (root ds) q.inv (x ‹Fin t›) (⟨i,eq ▸ hi⟩ : Fin m) =
        backward (root ds) q.inv (x ‹Fin t›) (⟨i,hi⟩ : Fin n) := by
      subst m; rfl
    exact he _ _ len _ (hj _)
  · rename_i hj
    obtain ⟨i,hi⟩ := Classical.not_forall.mp hj
    symm
    apply prod_zero _ i
    simp [Transform.weight,hi]

end ThinMatmul.PackedFourier.X
