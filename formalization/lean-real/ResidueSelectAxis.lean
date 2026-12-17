import ResidueSelectPart

/-! Attach the correct signed expression to the main edge and to each
extra edge in schedule order, using the copy number and source index. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open Initial Layer SpareCopies
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h P : ℕ} {hm : 0 < M} {S T : Type}

def Valid (hm : 0 < M) (h : ℕ) (a : Expr M) (x : K hm) : Prop :=
  a.size ≤ axisSize M h + 1 ∧ a.eval hm = (M:K hm)^h * x ∧ Light hm h x

theorem forward {a : Expr M} {x : K hm} (ok : Represents hm h a x)
    (l : Light hm h x) : Valid hm h a x := ⟨ok.1.trans (Nat.le_succ _),ok.2,l⟩

theorem opposite {a : Expr M} {x : K hm} (ok : Represents hm h a x)
    (l : Light hm h x) : Valid hm h (.neg a) (-x) := by
  refine ⟨?_,?_,l.neg⟩
  · rw [size,add_comm]
    exact Nat.succ_le_succ ok.1
  · rw [eval,ok.2]
    have aux {R : Type} [Lean.Grind.CommRing R] (y z : R) : -(y*z) = y*(-z) := by grind
    exact aux _ _

theorem one (hm : 0 < M) (h : ℕ) : Valid hm h (ident M h) 1 :=
  forward (ident_ok ..) (Light.unit ..)

def Edge (hm : 0 < M) (h : ℕ) (u : S × Expr M) (v : S × K hm) :=
  u.1 = v.1 ∧ Valid hm h u.2 v.2

abbrev Wires (M : ℕ) (S : Type) := List (S × Expr M)
def Matches (hm : 0 < M) (h : ℕ) (u : Wires M S) (r : Row (K hm) S P) :=
  List.Forall₂ (Edge hm h) u (r.main :: r.extra)

def rename (f : S → T) (u : Wires M S) : Wires M T :=
  u.map fun e => (f e.1,e.2)

theorem Matches.map {u : Wires M S} {r : Row (K hm) S P} (a : Matches hm h u r)
    (f : S → T) : Matches hm h (rename f u) (r.map f) := by
  suffices ∀ {xs : Wires M S} {ys : List (S × K hm)}, List.Forall₂ (Edge hm h) xs ys →
      List.Forall₂ (Edge hm h) (rename f xs) (ys.map fun e => (f e.1,e.2)) by
    exact this a
  intro xs ys e
  induction e with
  | nil => exact .nil
  | cons g _ ih => exact .cons ⟨congrArg f g.1,g.2⟩ ih

private theorem same_map {X : Type} (xs : List X) (f : X → S × Expr M)
    (g : X → S × K hm) (a : ∀ x, Edge hm h (f x) (g x)) :
    List.Forall₂ (Edge hm h) (xs.map f) (xs.map g) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .cons (a x) ih

/-- Recover the source enumeration by issuing the same cross row
over integers with a constant zero operator. This carries out the
same schedule deduplication without any localized matrix evaluation. -/
def sources {I : Type} [DecidableEq I] (rows : Schedule I) (z : Slots h I)
    (src : Fin (h+1)) :=
  (Layer.cross rows (Nat.le_refl _) z (1:ℤ) 1 (fun _ _ => 0) src).extra.map Prod.fst

def axis (hm : 0 < M) (h p : ℕ) (dir : Bool)
    {I : Type} [DecidableEq I] (rows : Schedule I) (z : Slots h I) : Wires M (Slots h I) :=
  let code := fun (back : Bool) (n : ℕ) (j : I) =>
    pick hm h rows.size back n (rows.entries.idxOf z.2) (rows.entries.idxOf j)
  (z,ident M h) ::
    if dir then
      if left p z.1 then
        (sources rows z (SpareCopies.next z.1)).map fun y => (y,code false (z.1.val+1) y.2)
      else []
    else
      if right p z.1 then
        (sources rows z (prev z.1)).map fun y => (y,Expr.neg (code true z.1.val y.2))
      else []

private theorem number {n : ℕ} (i : Fin n) :
    (List.finRange n).idxOf i = i.val := by
  let j : Fin (List.finRange n).length := ⟨i.val,by simp⟩
  have e : (List.finRange n).get j = i := by rw [List.get_eq_getElem,List.getElem_finRange];rfl
  have h := List.get_idxOf (List.nodup_finRange n) j
  rw [e] at h
  exact h

theorem channel_ok (hm : 0 < M) (h p : ℕ) (dir : Bool)
    (a : Factor (K hm)) [inst : DecidableEq a.idx] (fit : a.rows.size ≤ P)
    (ok : ∃ v : Part M, a = (digit hm v).factor) (z : Slots h a.idx) :
    Matches hm h (axis hm h p dir a.rows z) ((Layer.channel h p 1 dir a fit).step z) := by
  obtain ⟨v,rfl⟩ := ok
  change DecidableEq (Fin v.size) at inst
  have ei : inst = instDecidableEqFin v.size := Subsingleton.elim .. 
  subst inst
  let rows := Schedule.fin v.size
  change Slots h (Fin v.size) at z
  have coord (n : ℕ) (le : n ≤ h) (j : Fin v.size) (b : Bool) :
      Represents hm h (pick hm h rows.size b n (rows.entries.idxOf z.2) (rows.entries.idxOf j))
        (term hm v b n z.2 j) := by
    change Represents hm h (pick hm h (Schedule.fin v.size).size b n ((List.finRange _).idxOf _)
      ((List.finRange _).idxOf _)) _
    rw [number,number,Schedule.size_fin]
    exact pick_ok hm v b le z.2 j
  have lit := @Initial.controlled M hm h v (instDecidableEqFin v.size)
  cases dir
  · simp only [Matches,axis,Layer.channel,Bool.false_eq_true,ite_false,Layer.down]
    by_cases e : right p z.1
    · simp only [e,↓reduceIte]
      apply List.Forall₂.cons ⟨rfl,one hm h⟩
      simp only [sources,Layer.cross,List.map_map,Function.comp_def]
      apply same_map
      intro j
      refine ⟨rfl,?_⟩
      simp only [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul]
      have le := Nat.le_of_lt_succ z.1.isLt
      exact opposite (coord _ le j true) (lit _ le z.2 j).2
    · simp only [e,↓reduceIte]
      exact .cons ⟨rfl,one hm h⟩ .nil
  · simp only [Matches,axis,Layer.channel,ite_true,Layer.up]
    by_cases e : left p z.1
    · simp only [e,↓reduceIte]
      apply List.Forall₂.cons ⟨rfl,one hm h⟩
      simp only [sources,Layer.cross,List.map_map,Function.comp_def]
      apply same_map
      intro j
      refine ⟨rfl,?_⟩
      simp only [Lean.Grind.Semiring.one_mul]
      exact forward (coord _ e.1 j false) (lit _ e.1 z.2 j).1
    · simp only [e,↓reduceIte]
      exact .cons ⟨rfl,one hm h⟩ .nil

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
