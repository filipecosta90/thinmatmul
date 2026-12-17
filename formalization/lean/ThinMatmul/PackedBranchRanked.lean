import ThinMatmul.PackedBranchEmit

/-!
# From one routed root to all ranks

The zero corner survives common preprocessing, independent repetitions
and branch-specific relabelings. A batch can use different incoming
shared-index lengths and polynomial parameters at its different roots.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.PackedHistory (Active Rank Batch)
universe u
variable {K : Type u} [CommRing K] {s : Bool} {n v w a b c r l : Nat}

structure Fork (T : Tensor K) (D : Bool → Tensor K) where
  step : ∀ i, Restriction T (D i)
  zero : ∀ i, ∀ x ∈ (D i).xs, ∀ y ∈ (D false).ys, ∀ z ∈ (D true).zs,
    T.form ((step i).maps.left x) ((step false).maps.right y) ((step true).maps.out z) = 0

namespace Fork
variable {T U C : Tensor K} {D E : Bool → Tensor K}

def prepend (f : Fork T D) (g : Restriction U T) : Fork U D where
  step i := g.thenDo (f.step i)
  zero i x hx y hy z hz := (Maps.apply g.valid _ _ _).trans (f.zero i x hx y hy z hz)

def post (f : Fork T D) (g : ∀ i, Restriction (D i) (E i)) : Fork T E where
  step i := (f.step i).thenDo (g i)
  zero i x _ y _ z _ := PackedRestriction.continued _ _ _ _ _ _ (f.zero i) x y z

def keep [DecidableEq C.X] [DecidableEq C.Y] [DecidableEq C.Z]
    (f : Fork T D) (nd : C.Distinct) : Fork (T.prod C) (fun i => (D i).prod C) where
  step i := (f.step i).keep nd
  zero i x hx y hy z hz :=
    (Tensor.form_prod T C ((f.step i).maps.left x.1) ((f.step false).maps.right y.1)
      ((f.step true).maps.out z.1) ((Restriction.pass nd).maps.left x.2)
      ((Restriction.pass nd).maps.right y.2) ((Restriction.pass nd).maps.out z.2)).trans
      (by rw [f.zero i _ (member hx).1 _ (member hy).1 _ (member hz).1,Semiring.zero_mul])

theorem forbidden (f : Fork T D) (i j k : Bool) (ej : j = false) (ek : k = true) :
    ∀ x ∈ (D i).xs, ∀ y ∈ (D j).ys, ∀ z ∈ (D k).zs,
    T.form ((f.step i).maps.left x) ((f.step j).maps.right y) ((f.step k).maps.out z) = 0 := by
  subst j; subst k
  exact f.zero i

end Fork

def Split.single {u₀ m : Nat} (S : Split K u₀ m a b c r) :
    Fork (root K u₀ m a b r) (leaf K u₀ m a b c) where
  step := S.restrict
  zero i t _ x hx y _ := S.vanish i t x y hx

noncomputable def Split.wired (S : Split K (n+1) (ReaderSwap.p s n) a b c r)
    (hn : 0 < n) (ready : ReaderSwap.Ready s n v) (crop : v ≤ w) :
    Fork (parent K s hn w a b r) (fun q => offspring K s q n v a b c) :=
  ((S.single.keep (index_nd v)).prepend (start K hn ready crop a b r)).post
    (finish K hn ready a b c)

noncomputable def Split.routed (S : Split K (n+1) (ReaderSwap.p s n) a b c r)
    (hn : 0 < n) (w : Nat) : Fork (parent K s hn w a b r)
      (fun q => offspring K s q n (ReaderSwap.rounded s n w) a b c) :=
  S.wired hn (ReaderSwap.ready_rounded s n w) (ReaderSwap.round_loss hn s w).1

def product (K : Type u) [CommRing K] : (l : Nat) → (Fin l → Tensor K) → Tensor K
  | 0,_ => diag K [()]
  | l+1,T => (T 0).prod (product K l (fun i => T i.succ))

def outcome (D : Fin l → Bool → Tensor K) (q : Fin l → Bool) :=
  product K l (fun i => D i (q i))

def batch : (l : Nat) → {T : Fin l → Tensor K} → {D : Fin l → Bool → Tensor K} →
    (∀ i, Fork (T i) (D i)) → (q : Fin l → Bool) →
    Restriction (product K l T) (outcome D q)
  | 0,_,_,_,_ => (MultiTensor.Rank.direct [()] (by simp)).formula
  | l+1,_,_,f,q => ((f 0).step (q 0)).parallel
      (batch l (fun i => f i.succ) (fun i => q i.succ))

theorem batch_zero {T : Fin l → Tensor K} {D : Fin l → Bool → Tensor K}
    (f : ∀ i, Fork (T i) (D i)) (i j k : Fin l → Bool)
    (bad : ∃ h, j h = false ∧ k h = true) :
    ∀ x ∈ (outcome D i).xs, ∀ y ∈ (outcome D j).ys, ∀ z ∈ (outcome D k).zs,
      (product K l T).form ((batch l f i).maps.left x)
        ((batch l f j).maps.right y) ((batch l f k).maps.out z) = 0 := by
  induction l with
  | zero => obtain ⟨h,_⟩ := bad; exact Fin.elim0 h
  | succ l ih =>
    intro x hx y hy z hz
    let tail := fun q : Fin (l+1) → Bool =>
      batch l (fun w => f w.succ) (fun h => q h.succ)
    refine (Tensor.form_prod (T 0) (product K l (fun h => T h.succ))
      (((f 0).step (i 0)).maps.left x.1) (((f 0).step (j 0)).maps.right y.1)
      (((f 0).step (k 0)).maps.out z.1) ((tail i).maps.left x.2) ((tail j).maps.right y.2)
      ((tail k).maps.out z.2)).trans ?_
    obtain ⟨h,hj,hk⟩ := bad
    cases h using Fin.cases with
    | zero =>
      have head := (f 0).forbidden (i 0) _ _ hj hk x.1 (member hx).1
        y.1 (member hy).1 z.1 (member hz).1
      exact (congrArg (· * _) head).trans (Semiring.zero_mul _)
    | succ h =>
      have eq := ih (fun w => f w.succ) (fun w => i w.succ) (fun w => j w.succ)
        (fun w => k w.succ) ⟨h,hj,hk⟩ x.2 (member hx).2 y.2 (member hy).2 z.2 (member hz).2
      exact (congrArg (_ * ·) eq).trans (Semiring.mul_zero _)

def ranked {R : Type} [DecidableEq R] {b : Batch} (A : Active R b)
    {T : Fin b.s → Tensor K} {D : Fin b.s → Bool → Tensor K} (f : ∀ i, Fork (T i) (D i)) :
    PackedRestriction.Siblings (product K b.s T) (fun i => outcome D (Split.bits A i)) where
  step i := batch _ f (Split.bits A i)
  zero i j k ne := batch_zero f (Split.bits A i) _ _ (Split.mismatch A j k ne)

end ThinMatmul.PackedBranch.Parallel
