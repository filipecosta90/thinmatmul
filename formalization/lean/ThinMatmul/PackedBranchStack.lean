import ThinMatmul.PackedBranchAccess

/-!
# A batch of polynomial factors with a single dot

The shape at each factor may depend on its label. The coefficient
identity records equality of the flattened dot and every monomial
constraint. Completeness of each coordinate list is retained.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.MultiState (Shape)
open ThinMatmul.Copies (combine)
universe u
variable {K : Type u} [CommRing K] {s v w : Nat}

structure Atom (T : Tensor K) (v : Nat) (a : Shape) where
  distinct : T.Distinct
  x : AtomAccess T.xs 1 a.x
  y : AtomAccess T.ys v a.y
  z : AtomAccess T.zs v a.z
  correct : ∀ i j k, T.coeff i j k = if y.tag j = z.tag k ∧
    a.ok (x.degree i) (y.degree j) (z.degree k) then 1 else 0

structure Stack (T : Tensor K) (v : Nat) (a : Fin s → Shape) where
  distinct : T.Distinct
  x : Access T.xs 1 (fun i => (a i).x)
  y : Access T.ys v (fun i => (a i).y)
  z : Access T.zs v (fun i => (a i).z)
  correct : ∀ i j k, T.coeff i j k = if y.tag j = z.tag k ∧
    ∀ h, (a h).ok (x.degree i h) (y.degree j h) (z.degree k h) then 1 else 0

namespace Stack

def nil (a : Fin 0 → Shape) : Stack (diag K [()]) 1 a where
  distinct := ⟨by simp [diag],by simp [diag],by simp [diag]⟩
  x := Access.nil _
  y := Access.nil _
  z := Access.nil _
  correct := by
    intro i j k
    simp [diag,delta,Access.nil,Semiring.mul_one]

def cons {T U : Tensor K} (a : Fin (s+1) → Shape) (f : Atom T v (a 0))
    (g : Stack U w (fun i => a i.succ)) : Stack (T.prod U) (v*w) a where
  distinct := f.distinct.prod g.distinct
  x := Access.cons (fun i => (a i).x) f.x g.x
  y := Access.cons (fun i => (a i).y) f.y g.y
  z := Access.cons (fun i => (a i).z) f.z g.z
  correct := by
    intro i j k
    simp only [Tensor.prod,Access.cons,f.correct,g.correct,combine_same,Fin.forall_fin_succ,
      Fin.cases_zero,Fin.cases_succ]
    grind

def assemble : (s : Nat) → {T : Fin s → Tensor K} → {v : Fin s → Nat} →
    {a : Fin s → Shape} → (∀ i, Atom (T i) (v i) (a i)) →
    Stack (product K s T) (List.ofFn v).prod a
  | 0,T,v,a,_ => by rw [List.ofFn_zero]; exact nil a
  | s+1,T,v,a,f => by
    rw [List.ofFn_succ,List.prod_cons]
    exact cons a (f 0) (assemble s (fun i => f i.succ))

end Stack

def packetShape (a b c : Nat) (q : Bool) : Shape :=
  ⟨a+1,if q then c+a else b,if q then c else b+a,if q then .y else .z⟩

def atom {I : Type} [DecidableEq I] (K : Type u) [CommRing K] (a b c : Nat)
    (q : Bool) (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l) (eq : l.length = v) :
    Atom ((tape K a b c q).prod (pairTensor K l)) v (packetShape a b c q) where
  distinct := (tape_nd ..).prod (pair_nd nd)
  x := degreeAccess _
  y := tagAccess _ _ nd cover eq
  z := tagAccess _ _ nd cover eq
  correct := by
    intro i j k
    have hit : serial l cover eq j.2 = serial l cover eq k.2 ↔ j.2 = k.2 :=
      ⟨fun e => serial_inj e,congrArg _⟩
    simp only [Tensor.prod,tape,pairTensor,degreeAccess,tagAccess,delta,packetShape,
      Shape.ok,hit]
    cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> grind

end ThinMatmul.PackedBranch.Parallel
