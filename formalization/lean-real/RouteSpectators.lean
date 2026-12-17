import RouteProduct
import LiveLayer

namespace ThinMatmul.LiveCap.Inventory

open PackedBranch (Job Layout)
open PackedHistory (Rank)
open BlockVariance (Reader)
open BlockVariance.Reader (Space Word Cursor)
open ReaderPolicy (Setup)
open scoped Classical
noncomputable section
local instance {R : Type} [Lean.Grind.CommRing R] {N : ℕ}
    (a : Reader R N) : DecidableEq (Sigma (Window.Point a.shape)) := a.eq
variable {R : Type} [Lean.Grind.CommRing R] {s v w m n : ℕ}

private theorem permute {l t : List R} (p : l.Perm t) : l.prod = t.prod := by
  induction p with
  | nil => rfl
  | cons _ _ ih => rw [List.prod_cons,List.prod_cons,ih]
  | swap a b l =>
    simp only [List.prod_cons]
    rw [← Lean.Grind.Semiring.mul_assoc, ← Lean.Grind.Semiring.mul_assoc,
      Lean.Grind.CommSemiring.mul_comm a]
  | trans _ _ h g => exact h.trans g

private theorem times (l t : List R) : (l++t).prod = l.prod*t.prod := by
  induction l with
  | nil => exact (Lean.Grind.Semiring.one_mul _).symm
  | cons x l ih =>
    rw [List.cons_append,List.prod_cons,ih,List.prod_cons,Lean.Grind.Semiring.mul_assoc]

theorem prod_split (π : MultiState.Split s v w) (len : n = s) (f : Fin n → R) :
    (List.ofFn f).prod =
      (List.ofFn fun i => f (Fin.cast len.symm (π.pos (.inl i)))).prod *
      (List.ofFn fun i => f (Fin.cast len.symm (π.pos (.inr i)))).prod := by
  subst n
  let a := fun i => π.pos (.inl i)
  let b := fun i => π.pos (.inr i)
  have inj : Function.Injective π.pos := Function.LeftInverse.injective π.at_pos
  have nd : (List.ofFn a ++ List.ofFn b).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr
      (fun _ _ e => Sum.inl.inj (inj e)),List.nodup_ofFn.mpr
        (fun _ _ e => Sum.inr.inj (inj e)),?_⟩
    intro i hi j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
    intro e
    have h : Sum.inl i = Sum.inr j := inj e
    contradiction
  have order : (List.finRange s).Perm (List.ofFn a ++ List.ofFn b) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr
    intro i
    simp only [List.mem_finRange,List.mem_append,List.mem_ofFn,true_iff]
    rw [← π.at_read i]
    cases π.read i with
    | inl x => exact .inl ⟨x,rfl⟩
    | inr x => exact .inr ⟨x,rfl⟩
  have p := permute (order.map f)
  rw [List.map_append,List.map_ofFn,List.map_ofFn,times] at p
  rw [List.ofFn_eq_map]
  exact p


variable {N : ℕ} {l : List (Reader R N)} {a : Reader R N} {t : ℕ}
    (S : Setup l) (q : Word l) (x y : Space l)

open ReaderResidue
open BlockVariance.Reader (Local)

/-- Actual site of a split. Both ends refer to chart positions and
carry their unrounded old and rounded returned coordinates. -/
structure Visit (t : ℕ) (i : Cursor a l) (bit : Bool) where
  atDigit : t < a.m
  choice : Safe a.D ⟨t,atDigit⟩
  old : a.D.Labels
  new : a.D.Labels
  enter : (S.rounds i ⟨t,atDigit⟩ q).select old = some choice.toChoice
  exit : (S.rounds i ⟨t,atDigit⟩ q).select new = some choice.toChoice
  src : (choice.base.orient choice.other).Point
  dst : (choice.child bit).Point
  input : i.read y = original (S.rounds i ⟨t,atDigit⟩ q) choice old enter src
  output : i.read x = later (S.rounds i ⟨t,atDigit⟩ q) choice new exit dst
  rank : (new ⟨t,atDigit⟩).1 = bit

variable {S q x y} {i : Cursor a l} {bit : Bool} (z : Visit S q x y t i bit)

def Visit.cell : Cell bit :=
  ⟨N,a.m,a.D,⟨t,z.atDigit⟩,a.shape,S.rounds i ⟨t,z.atDigit⟩ q,z.choice,z.old,z.new,
    z.enter,z.exit,z.src,z.dst⟩

private theorem same_delta {X : Type} {d e : DecidableEq X} (x : X) :
    @Layer.delta R _ _ d x = @Layer.delta R _ _ e x := by rw [Subsingleton.elim d e]

theorem Visit.atCell :
    S.atTime q t i (Layer.delta (i.read x)) (i.read y) = z.cell.value R := by
  rw [Setup.atTime,dite_eq_left z.atDigit,z.output,z.input]
  exact congrArg (fun v => (S.select i ⟨t,z.atDigit⟩ q).map v _) (same_delta _)

variable (S q x y t)

def Idle (i : Cursor a l) :=
  ∀ h : t < a.m, (S.rounds i ⟨t,h⟩ q).select (i.read y).1 = none

theorem idle_at (i : Cursor a l) (skip : Idle t S q y i) :
    S.atTime q t i (Layer.delta (i.read x)) (i.read y) =
      if i.read y = i.read x then 1 else 0 := by
  by_cases h : t < a.m
  · rw [Setup.atTime,dite_eq_left h]
    exact (S.rounds i ⟨t,h⟩ q).skipped _ _ (skip h) (i.read y).2
  rw [Setup.atTime,dite_eq_right h]
  rfl


variable {j : Job} (α : Layout s j) (h : Rank j.batch)

abbrev occurrence {l : List (Reader R N)} (len : l.length = s) (i : Fin s) :=
  Cursor.fromFin l (Fin.cast len.symm i)

structure Slice (α : Layout s j) (h : Rank j.batch) (S : Setup l) (q : Word l)
    (t : ℕ) (x y : Space l) where
  len : l.length = s
  visit : ∀ i, Visit S q x y t (occurrence (l:=l) len (α.position i))
    (PackedBranch.Parallel.Split.bits α.active h i)
  idle : ∀ i, Idle t S q y (occurrence (l:=l) len (α.split.pos (.inr i)))

namespace Slice
variable {α h S q t x y} (z : Slice α h S q t x y)

def cells : Cells α h := fun i => (z.visit i).cell

def equal (i : Fin α.t) : Prop :=
  let c := occurrence (l:=l) z.len (α.split.pos (.inr i))
  c.read y = c.read x

private theorem same_cond (p : Prop) {d e : Decidable p} :
    @ite R p d 1 0 = @ite R p e 1 0 := by rw [Subsingleton.elim d e]

def stays : Prop := ∀ i, z.equal i
def agrees : Prop := z.stays ∧ ∀ i, (z.cells i).fixed

theorem layer [DecidableEq (Space l)] :
    S.layer q t (Layer.delta x) y =
      if z.stays then reading α h R z.cells else 0 := by
  rw [S.layer_entry,prod_split α.split z.len]
  let f (i : Fin l.length) :=
    let c := Cursor.fromFin l i
    S.atTime q t c (Layer.delta (c.read x)) (c.read y)
  have active : α.split.first (f ∘ Fin.cast z.len.symm) =
      fun i => (z.cells i).value R := funext fun i => (z.visit i).atCell
  have rest : α.split.last (f ∘ Fin.cast z.len.symm) =
      fun i => if z.equal i then (1:R) else 0 := by
    funext i
    unfold equal
    dsimp only
    exact (idle_at t S q x y _ (z.idle i)).trans
      (same_cond _)
  change (List.ofFn (α.split.first (f ∘ Fin.cast z.len.symm))).prod *
    (List.ofFn (α.split.last (f ∘ Fin.cast z.len.symm))).prod = _
  rw [active,rest,MultiState.indicator_prod z.equal]
  by_cases same : z.stays
  · rw [ite_eq_left same,ite_eq_left (show ∀ i, z.equal i from same),Lean.Grind.Semiring.mul_one]
    rfl
  rw [ite_eq_right same,ite_eq_right (show ¬∀ i, z.equal i from same),Lean.Grind.Semiring.mul_zero]

end Slice
end
end ThinMatmul.LiveCap.Inventory
