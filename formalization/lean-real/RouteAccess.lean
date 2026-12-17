import RouteRows

namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ReaderSwap (p Digit rounded)
open PackedHistory (Batch Active Rank)
universe u
variable {K : Type u} [CommRing K] {l n a b c r : Nat} {s : Bool}

open MultiState (Shape)
variable {T U : Tensor K} {v w : Nat}

def Unique {I J L : Type} (t : I → J) (f : I → L) :=
  ∀ ⦃x y⦄, t x = t y → f x = f y → x = y

def Atom.closed {a : Shape} (g : Atom T v a) : Prop :=
  Unique g.x.tag g.x.degree ∧ Unique g.y.tag g.y.degree ∧ Unique g.z.tag g.z.degree

def Stack.closed {a : Fin l → Shape} (g : Stack T v a) : Prop :=
  Unique g.x.tag g.x.degree ∧ Unique g.y.tag g.y.degree ∧ Unique g.z.tag g.z.degree

theorem atom_closed {I : Type} [DecidableEq I] (K : Type u) [CommRing K] (a b c : Nat)
    (q : Bool) (l : List I) (nd : l.Nodup) (cover : ∀ i, i ∈ l) (eq : l.length = v) :
    (atom K a b c q l nd cover eq).closed := by
  refine ⟨?_,?_,?_⟩
  · intro x y _ e
    exact Prod.ext (Fin.ext e) (Subsingleton.elim ..)
  · intro x y h e
    exact Prod.ext (Fin.ext e) (serial_inj (l:=l) (cover:=cover) (eq:=eq) h)
  · intro x y h e
    exact Prod.ext (Fin.ext e) (serial_inj (l:=l) (cover:=cover) (eq:=eq) h)

theorem closed_atom_cast {a b : Shape} (g : Atom T v b) (hg : g.closed) (eq : a = b)
    (e : Atom T v a = Atom T v b) : (Eq.mpr e g).closed := by
  subst a
  exact hg

theorem closed_cons {I J : Type} {xs : List I} {ys : List J} {a : Fin (l+1) → Nat}
    {x : AtomAccess xs v (a 0)} {y : Access ys w (fun i => a i.succ)}
    (hx : Unique x.tag x.degree) (hy : Unique y.tag y.degree) :
    Unique (Access.cons a x y).tag (Access.cons a x y).degree := by
  intro i j h e
  obtain ⟨h₁,h₂⟩ := (combine_same ..).mp h
  exact Prod.ext (hx h₁ (congrFun e 0)) (hy h₂ (funext fun t => congrFun e t.succ))

theorem Stack.cons_closed {a : Fin (l+1) → Shape} (f : Atom T v (a 0))
    (g : Stack U w (fun i => a i.succ)) (hf : f.closed) (hg : g.closed) :
    (Stack.cons a f g).closed :=
  ⟨closed_cons (a:=fun i => (a i).x) hf.1 hg.1,
    closed_cons (a:=fun i => (a i).y) hf.2.1 hg.2.1,
    closed_cons (a:=fun i => (a i).z) hf.2.2 hg.2.2⟩

theorem Stack.cast_closed {a : Fin l → Shape} (g : Stack T v a) (hg : g.closed)
    (eq : w = v) (e : Stack T w a = Stack T v a) : (Eq.mpr e g).closed := by
  subst w
  exact hg

theorem Stack.assemble_closed {T : Fin l → Tensor K} {v : Fin l → Nat} {a : Fin l → Shape}
    (f : ∀ i, Atom (T i) (v i) (a i)) (hf : ∀ i, (f i).closed) :
    (Stack.assemble l f).closed := by
  induction l with
  | zero =>
    rw [Stack.assemble]
    apply Stack.cast_closed
    · exact ⟨fun _ _ _ _ => rfl,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    · rw [List.ofFn_zero,List.prod_nil]
  | succ l ih =>
    rw [Stack.assemble]
    apply Stack.cast_closed
    · exact Stack.cons_closed _ _ (hf 0) (ih (fun i => f i.succ) (fun i => hf _))
    · rw [List.ofFn_succ,List.prod_cons]

variable {R : Type} [DecidableEq R] {t : Batch}
theorem before_closed (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (a b r : Nat) (w : Fin t.s → Nat) : (before (t:=t) K s hn a b r w).closed :=
  Stack.assemble_closed _ (fun _ => atom_closed ..)

theorem after_closed (K : Type u) [CommRing K] (s : Bool) (n a b c : Nat)
    (w : Fin t.s → Nat) (A : Active R t) (j : Rank t) :
    (after K s n a b c w A j).closed := by
  apply Stack.assemble_closed
  intro i
  apply closed_atom_cast
  · exact atom_closed ..
  · by_cases h : A.labels j i = 3 <;> simp [MultiState.child,MultiState.Block.active,
      Interpolate.sourceLength,Interpolate.targetLength,packetShape,Split.bits,h]

end ThinMatmul.PackedBranch.Parallel
