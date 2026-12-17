import ThinMatmul.GradedExpansionCutoff
import ThinMatmul.BaseChange

/-!
From a sequence of graded maps computing the first forms to a scalar
formula for the earlier finite formula lemma. The program gives one linear form per stored
address and one product per surviving path. No bound on the number
of unexpanded output slots is charged to the extra-form count.
-/
namespace ThinMatmul.Copies
open Lean.Grind ThinMatmul.Transpose ThinMatmul.GradedExpansion
open ThinMatmul.GradedExpansion.Plan (sumOn sumOn_cons sumOn_nil)
universe u v w
variable {K : Type u} [CommRing K] {S : Type} {I : Type v}
  {d b k r t P n : Nat}

theorem sum_get (l : List I) (f : I → K) :
    sumOn (List.finRange l.length) (fun i => f (l.get i)) = sumOn l f := by
  have g : (List.finRange l.length).map l.get = l := by
    apply List.ext_getElem <;> simp
  exact (congrArg List.sum ((List.map_map ..).symm.trans (congrArg (List.map f) g)))

theorem sum_join (s : List (Fin r)) (l : Fin r → List I) (f : Fin r × I → K) :
    sumOn (s.flatMap fun w => (l w).map (w, ·)) f =
      sumOn s (fun w => sumOn (l w) (fun z => f (w,z))) := by
  induction s with
  | nil => rfl
  | cons w s ih =>
    have app (a b : List K) : (a++b).sum = a.sum + b.sum := by
      induction a <;> simp_all only [List.nil_append,List.cons_append,List.sum_nil,List.sum_cons] <;> grind
    unfold sumOn at *
    rw [List.flatMap_cons,List.map_append,app,ih,List.map_map]
    rfl

structure Staged (K : Type u) (S : Type) (d b k r t P n : Nat) where
  plan : Plan K S t P
  entry : S → XIndex d b
  slot : Fin r → S
  right : Fin r → YIndex d b k → K
  output : YIndex d b k → Fin r → K
  cache : List (Nat × S)
  covers : ∀ j s, plan.stored j s → (j,s) ∈ cache

namespace Staged
variable (F : Staged K S d b k r t P n) [DecidableEq S]

def Correct :=
  ∀ (X : XIndex d b → K) (Y : YIndex d b k → K) (o : YIndex d b k),
    sumOn (List.finRange r) (fun w => F.output o w *
      (F.plan.eval (X ∘ F.entry) n (F.slot w) *
       pairing (schedule d b k).entries (F.right w) Y)) =
    Formula.target o X Y

def row (j : Nat) (s : S) : Row d b F.cache.length :=
  if j = 0 then .inl (F.entry s)
  else if h : (j,s) ∈ F.cache then
    .inr ⟨F.cache.idxOf (j,s),List.idxOf_lt_length_of_mem h⟩
  else .inl (F.entry s)

def gates := (List.finRange r).flatMap fun w =>
  (F.plan.expand n (F.slot w)).map (w, ·)

def formula : Formula K d b k F.gates.length F.cache.length where
  extra l i :=
    let p := F.cache.get l
    F.plan.eval ((basis i) ∘ F.entry) p.1 p.2
  choose a :=
    let z := (F.gates.get a).2
    F.row z.depth z.slot
  right a y :=
    let w := F.gates.get a
    w.2.coeff * F.right w.1 y
  output o a := F.output o (F.gates.get a).1

omit [DecidableEq S] in
theorem coordinates (j : Nat) (s : S) (X : XIndex d b → K) :
    pairing (schedule d b b).entries
      (fun i => F.plan.eval (basis i ∘ F.entry) j s) X =
      F.plan.eval (X ∘ F.entry) j s := by
  let l := schedule d b b
  induction j generalizing s with
  | zero =>
    have nd : l.entries.Nodup :=
      Dense.distinct_pair _ _ (List.nodup_finRange _) FiniteFormula.grid_nd
    have h (i : XIndex d b) : (basis i : XIndex d b → K) (F.entry s) =
        basis (F.entry s) i := by
      simp only [basis,put]
      grind
    simp only [Plan.eval,Function.comp_apply,h]
    exact pairing_basis l nd (F.entry s) X
  | succ j ih =>
    rw [Plan.eval]
    change ScanCircuit.sumOn l.entries (fun i => _ * X i) =
      ScanCircuit.sumOn _ _
    simp only [Plan.eval,show @sumOn K _ (Move P) = ScanCircuit.sumOn from rfl,
      mul_out,Semiring.mul_assoc]
    rw [PacketRecovery.packet_swap (fun i z => F.plan.mul j s z *
      (F.plan.eval (basis i ∘ F.entry) j (F.plan.prev j s z) * X i))]
    simp only [ScanCircuit.sumOn_mul]
    exact congrArg (ScanCircuit.sumOn _) (funext fun z =>
      congrArg (F.plan.mul j s z * ·) (ih _))

theorem cached (X : XIndex d b → K) (j : Nat) (s : S)
    (stop : j = 0 ∨ F.plan.stored j s) :
    F.formula.left X (F.row j s) = F.plan.eval (X ∘ F.entry) j s := by
  by_cases hj : j = 0
  · subst j; simp [row,Formula.left,Plan.eval]
  have mem := F.covers _ _ (stop.resolve_left hj)
  rw [row,ite_eq_right hj,dite_eq_left mem,Formula.left]
  simp only [formula,List.get_eq_getElem,List.getElem_idxOf]
  exact F.coordinates j s X


theorem by_gate (X : XIndex d b → K) (Y : YIndex d b k → K) (o : YIndex d b k)
    (w : Fin r) :
    sumOn (F.plan.expand n (F.slot w)) (fun z =>
      F.output o w * (F.formula.left X (F.row z.depth z.slot) *
        pairing (schedule d b k).entries (fun i => z.coeff * F.right w i) Y)) =
    F.output o w * (F.plan.eval (X ∘ F.entry) n (F.slot w) *
        pairing (schedule d b k).entries (F.right w) Y) := by
  have eq (c : K) : pairing (schedule d b k).entries (fun i => c * F.right w i) Y =
      c * pairing (schedule d b k).entries (F.right w) Y := by
    unfold pairing
    simp only [Semiring.mul_assoc]
    exact ScanCircuit.sumOn_mul _ _ _
  have out (l : List (Term K S)) (f : Term K S → K) :
      sumOn l (fun z => F.output o w * f z) = F.output o w * sumOn l f := by
    induction l <;> simp_all only [sumOn_nil, sumOn_cons] <;> grind
  simp only [eq]
  rw [out]
  exact congrArg (F.output o w * ·) (F.plan.product_expansion n (F.slot w) (X ∘ F.entry)
    (fun j s => F.formula.left X (F.row j s)) (F.cached X) _)

theorem formula_correct (ok : F.Correct) : F.formula.Correct := by
  intro X Y c i j
  let o : YIndex d b k := (c,i,j)
  let term := fun w : Fin r × Term K S => F.output o w.1 *
    (F.formula.left X (F.row w.2.depth w.2.slot) *
      pairing (schedule d b k).entries (fun i => w.2.coeff * F.right w.1 i) Y)
  refine (sum_get F.gates term).trans ?_
  unfold gates
  rw [sum_join]
  refine Eq.trans ?_ (ok X Y o)
  exact congrArg (sumOn _) (funext fun w => F.by_gate X Y o w)

omit [DecidableEq S] in
theorem gate_count {m : Nat} (limit : ∀ s, (F.plan.expand n s).length ≤ m) :
    F.gates.length ≤ r*m := by
  unfold gates
  rw [List.length_flatMap]
  apply Panel.fin_sum_le
  intro i
  rw [List.length_map]; exact limit _

/-- Only a staged realization for the independent copies and numerical
bounds on its stages are needed. Every intermediate map from the staged
data to the single finite scalar formula is constructed above. -/
theorem finish {L : Type v} {U : Type w} [CommRing L] [CommRing U]
    {a H m B h : Nat} (D : Coordinates U K a) (f : Hom U L)
    (ok : F.Correct) (paths : ∀ s, (F.plan.expand n s).length ≤ m)
    (hp : 0 < H) (bp : 0 < b) (fit : H*H ≤ d)
    (side : 2 ≤ H*b) (cap : H*b ≤ B) (narrow : k ≤ H*b)
    (wide : (H*b)^(h-2) ≤ k^(2*h))
    (terms : (r*m*(a*a))^h ≤ (H*b*(H*b))^h*(H*b))
    (gap : 16^h*(F.cache.length*a) ≤ H*b*(H*b)) :
    FiniteFormula.ExistsFormula L B h :=
  F.formula.finish D f (F.formula_correct ok) hp bp fit side cap narrow wide
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (F.gate_count paths)) _) terms) gap

end Staged
end ThinMatmul.Copies
