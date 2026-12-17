import ThinMatmul.ReaderResidueParallel

/-!
# Invertible parts of the digit-preserving map

A part consists of the fine residues modulo h lying over one fixed
residue modulo the window minimum d. The ordinary diagonal operates
on that same part. The exchange diagonal goes to the reversed part.
Both statements are equalities for the strided map, with explicit
inverse maps. Dualizing gives the action on output functionals.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
universe u
variable {K : Type u} [CommRing K] {h d n : Nat} {s : Bool}

structure Iso (A B : Type u) where
  run : A → B
  undo : B → A
  left : ∀ x, undo (run x) = x
  right : ∀ y, run (undo y) = y

namespace Iso
variable {A B C : Type u}

def same (A : Type u) : Iso A A := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def thenDo (f : Iso A B) (g : Iso B C) : Iso A C where
  run x := g.run (f.run x)
  undo y := f.undo (g.undo y)
  left x := by rw [g.left,f.left]
  right y := by rw [f.right,g.right]

/-- Pullback through the inverse. Applied to linear functionals, this
    is the inverse transpose. -/
def dual (K : Type u) (f : Iso A B) : Iso (A → K) (B → K) where
  run x b := x (f.undo b)
  undo y a := y (f.run a)
  left x := funext fun a => congrArg x (f.left a)
  right y := funext fun b => congrArg y (f.right b)

omit [CommRing K] in
theorem paired (f : Iso A B) (x : A → K) (a : A) :
    (f.dual K).run x (f.run a) = x a := congrArg x (f.left a)
end Iso

structure Parts (A B : Fin d → Type u) where
  labels : Relabel d
  block : ∀ t, Iso (A t) (B (labels.run t))

namespace Parts
variable {A B C : Fin d → Type u}

def same (A : Fin d → Type u) : Parts A A :=
  ⟨.same d,fun t => .same (A t)⟩

/-- A prefix acts invertibly on each incoming residue. The new label
    depends only on the branch history, never on the shared indices. -/
def thenDo (f : Parts A B) (g : Parts B C) : Parts A C :=
  ⟨f.labels.thenDo g.labels,fun t => (f.block t).thenDo (g.block (f.labels.run t))⟩

def dual (K : Type u) (f : Parts A B) : Parts (fun t => A t → K) (fun t => B t → K) :=
  ⟨f.labels,fun t => (f.block t).dual K⟩

theorem reversible (f : Parts A B) (t : Fin d) (x : A t) (y : B (f.labels.run t)) :
    f.labels.undo (f.labels.run t) = t ∧
    (f.block t).undo ((f.block t).run x) = x ∧
    (f.block t).run ((f.block t).undo y) = y :=
  ⟨f.labels.left _,(f.block t).left _,(f.block t).right _⟩
end Parts

abbrev Fine (hd : 0 < d) (h : Nat) (t : Fin d) :=
  {r : Fin h // label hd r.val = t}

def reverseIndex (hd : 0 < d) (div : d ∣ h) (t : Fin d)
    (r : Fine hd h t) : Fine hd h t.rev :=
  ⟨r.val.rev,(label_reverse hd div r.val).trans (congrArg Fin.rev r.property)⟩

def restoreIndex (hd : 0 < d) (div : d ∣ h) (t : Fin d)
    (r : Fine hd h t.rev) : Fine hd h t :=
  ⟨r.val.rev,by rw [label_reverse hd div,r.property,Fin.rev_rev]⟩

def reverseDegree (z : QuotientRows K s n) : QuotientRows K s n :=
  fun i => z (i.1,i.2.rev)

omit [CommRing K] in
theorem reverse_twice (z : QuotientRows K s n) : reverseDegree (reverseDegree z) = z := by
  funext i
  simp [reverseDegree]

def ordinaryParts (K : Type u) [CommRing K] (s : Bool) (h : Nat)
    (hn : 0 < n) (hd : 0 < d) :
    Parts (fun t => Fine hd h t → OrdIn K s n) (fun t => Fine hd h t → OrdOut K s hn) where
  labels := .same d
  block _ := {
    run := fun x r => firstDiag hn (x r)
    undo := fun y r => firstInv hn (y r)
    left := fun x => funext fun r => first_left hn (x r)
    right := fun y => funext fun r => first_right hn (y r) }

def exchangeParts (K : Type u) [CommRing K] (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) :
    Parts (fun t => Fine hd h t → QuotientRows K s n) (fun t => Fine hd h t → Exchange K s n) where
  labels := .reverse d
  block t := {
    run := fun x r => coeff (reverseDegree (x (restoreIndex hd div t r)))
    undo := fun y r => reverseDegree (quotient (directions (y (reverseIndex hd div t r))))
    left := by
      intro x; funext r
      simp only [quotient_lift hn,reverse_twice]
      exact congrArg x (Subtype.ext (Fin.rev_rev _))
    right := by
      intro y; funext r
      simp only [reverse_twice,lift_quotient hn]
      exact congrArg y (Subtype.ext (Fin.rev_rev _)) }

/-- The diagonal part of the strided reader split. -/
def diagonal (hn : 0 < n) (x : Inputs K s n h) : Outputs K s hn h :=
  fun r => (firstDiag hn (x r).1,coeff (reverseDegree (x r.rev).2))

def diagonalInv (hn : 0 < n) (y : Outputs K s hn h) : Inputs K s n h :=
  fun r => (firstInv hn (y r).1,reverseDegree (quotient (directions (y r.rev).2)))

theorem diagonal_left (hn : 0 < n) (x : Inputs K s n h) :
    diagonalInv hn (diagonal hn x) = x := by
  funext r
  simp [diagonalInv,diagonal,first_left,quotient_lift hn,reverse_twice]

theorem diagonal_right (hn : 0 < n) (y : Outputs K s hn h) :
    diagonal hn (diagonalInv hn y) = y := by
  funext r
  simp [diagonalInv,diagonal,first_right,reverse_twice,lift_quotient hn]

theorem diagonal_of_assemble (hn : 0 < n) (x : Inputs K s n h) (r : Fin h) :
    (assemble hn x r).1 = (diagonal hn x r).1 ∧
    (assemble hn x r).2 = fun j => atPivot hn (synthesis (x r).1.val) j +
      (diagonal hn x r).2 j := ⟨rfl,rfl⟩

theorem ordinary_restriction (hn : 0 < n) (hd : 0 < d) (t : Fin d)
    (x : Inputs K s n h) (y : Outputs K s hn h) :
    ((ordinaryParts K s h hn hd).block t).run (fun r => (x r.val).1) =
      (fun r => (diagonal hn x r.val).1) ∧
    ((ordinaryParts K s h hn hd).block t).undo (fun r => (y r.val).1) =
      (fun r => (diagonalInv hn y r.val).1) := ⟨rfl,rfl⟩

theorem exchange_restriction (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) (t : Fin d)
    (x : Inputs K s n h) (y : Outputs K s hn h) :
    ((exchangeParts K s hn hd div).block t).run (fun r => (x r.val).2) =
      (fun r => (diagonal hn x r.val).2) ∧
    ((exchangeParts K s hn hd div).block t).undo (fun r => (y r.val).2) =
      (fun r => (diagonalInv hn y r.val).2) := ⟨rfl,rfl⟩

end ThinMatmul.ReaderResidue
