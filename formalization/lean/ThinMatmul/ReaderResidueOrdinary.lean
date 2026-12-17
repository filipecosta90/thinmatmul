import ThinMatmul.ReaderResidueExchange

/-!
# Ordinary diagonals as linear matrices

Use a₀=(p+1)n to combine a copy coordinate and a child monomial
into a nonpivot coordinate. The remaining axis has size n+1 on
both sides. This gives an explicit common indexing of the two ends
of the ordinary projection. All inputs are extended by zero.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.Copies (combine major minor)
open ThinMatmul.SpareCopies (Linear plus scale)
universe u
variable {K : Type u} [CommRing K] {d h n : Nat} {s : Bool}

def ordinal (hn : 0 < n) (z : Copy s n) (mem : z ∈ ordinaryList s hn) :
    Fin (a0 s n) :=
  ⟨(ordinaryList s hn).idxOf z,by
    rw [← ordinary_length s hn]
    exact List.idxOf_lt_length_of_mem mem⟩

theorem ordinal_spec (hn : 0 < n) (z : Copy s n) (mem : z ∈ ordinaryList s hn) :
    ordinary hn (ordinal hn z mem) = z :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)

theorem ordinal_at (hn : 0 < n) (i : Fin (a0 s n))
    (mem : ordinary hn i ∈ ordinaryList s hn) :
    ordinal hn (ordinary hn i) mem = i :=
  ordinary_inj hn (ordinal_spec hn _ mem)

abbrev OrdGrid (s : Bool) (n : Nat) (hd : 0 < d) (h : Nat) (t : Fin d) :=
  Fine hd h t × Fin (n+1) × Fin (p s n+1) × Fin n

def fillChild (hd : 0 < d) (t : Fin d) (x : OrdGrid s n hd h t → K)
    (r : Fine hd h t) : OrdIn K s n :=
  ⟨fun i j k => if ok : k < n then x (r,i,j,⟨k,ok⟩) else 0,by
    intro i j k hk
    simp [Nat.not_lt.mpr hk]⟩

def ordInput (K : Type u) [CommRing K] (s : Bool) (n : Nat) (hd : 0 < d) (h : Nat) (t : Fin d) :
    Iso (OrdGrid s n hd h t → K) (Fine hd h t → OrdIn K s n) where
  run := fillChild hd t
  undo x z := (x z.1).val z.2.1 z.2.2.1 z.2.2.2.val
  left x := by
    funext z
    simp [fillChild]
  right x := by
    funext r
    apply Subtype.ext
    funext i j k
    simp only [fillChild]
    split
    · rfl
    · exact ((x r).property i j k (by omega)).symm

def fillParent (hn : 0 < n) (hd : 0 < d) (t : Fin d) (x : OrdGrid s n hd h t → K)
    (r : Fine hd h t) : OrdOut K s hn :=
  ⟨fun z k => if e : z ∈ ordinaryList s hn then
      x (r,k,major hn (ordinal hn z e),minor hn (ordinal hn z e)) else 0,by
    intro j
    have miss : pivot hn j.1 ∉ ordinaryList s hn :=
      fun e => (ordinary_mem hn _).mp e ⟨j.1,rfl⟩
    simp [atPivot,miss]⟩

def ordOutput (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (hd : 0 < d) (h : Nat) (t : Fin d) :
    Iso (OrdGrid s n hd h t → K) (Fine hd h t → OrdOut K s hn) where
  run := fillParent hn hd t
  undo y z := (y z.1).val (ordinary hn (combine z.2.2.1 z.2.2.2)) z.2.1
  left x := by
    funext z
    have mem : ordinary hn (second := s) (combine z.2.2.1 z.2.2.2) ∈ ordinaryList s hn :=
      List.getElem_mem _
    simp only [fillParent,dite_eq_left mem]
    rw (config := { transparency := .default }) [ordinal_at hn _ mem,
      Copies.major_combine,Copies.minor_combine]
  right y := by
    funext r
    apply Subtype.ext
    funext z k
    simp only [fillParent]
    split
    · rename_i e
      rw (config := { transparency := .default }) [Copies.join_split,ordinal_spec]
    · rename_i e
      rcases partition hn z with ⟨i,rfl⟩ | ⟨j,rfl⟩
      · exact False.elim (e (List.getElem_mem _))
      · exact ((y r).property (j,k)).symm

def ordinaryIso (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (hd : 0 < d) (h : Nat) (t : Fin d) :
    Iso (OrdGrid s n hd h t → K) (OrdGrid s n hd h t → K) :=
  ((ordInput K s n hd h t).thenDo ((ordinaryParts K s h hn hd).block t)).thenDo
    (ordOutput K s hn hd h t).inverse

theorem project_add (hn : 0 < n) (x y : ReaderSwap.Array K s n) :
    project hn (fun z k => x z k + y z k) =
      fun z k => project hn x z k + project hn y z k := by
  have e : atPivot hn (fun z k => x z k + y z k) =
      fun t => atPivot hn x t + atPivot hn y t := rfl
  unfold project
  rw [e,direction_add]
  funext z k
  grind

theorem project_scale (hn : 0 < n) (a : K) (x : ReaderSwap.Array K s n) :
    project hn (fun z k => a*x z k) =
      fun z k => a*project hn x z k := by
  have e : atPivot hn (fun z k => a*x z k) = scale a (atPivot hn x) := rfl
  unfold project
  rw [e,direction_scale]
  funext z k
  grind

theorem fill_add (hd : 0 < d) (t : Fin d) (x y : OrdGrid s n hd h t → K)
    (r : Fine hd h t) :
    synthesis (fillChild hd t (plus x y) r).val =
      fun z k => synthesis (fillChild hd t x r).val z k +
        synthesis (fillChild hd t y r).val z k := by
  funext z k
  simp only [synthesis,fillChild,BinarySplit.U,PolynomialSplit.sub_at,PolynomialSplit.shift,plus]
  grind

theorem fill_scale (hd : 0 < d) (t : Fin d) (a : K) (x : OrdGrid s n hd h t → K)
    (r : Fine hd h t) :
    synthesis (fillChild hd t (scale a x) r).val =
      fun z k => a*synthesis (fillChild hd t x r).val z k := by
  funext z k
  simp only [synthesis,fillChild,BinarySplit.U,PolynomialSplit.sub_at,PolynomialSplit.shift,scale]
  grind

theorem ordinary_run (hn : 0 < n) (hd : 0 < d) (t : Fin d)
    (x : OrdGrid s n hd h t → K) (z : OrdGrid s n hd h t) :
    (ordinaryIso K s hn hd h t).run x z =
    project hn (synthesis (fillChild hd t x z.1).val)
      (ordinary hn (combine z.2.2.1 z.2.2.2)) z.2.1 := rfl

theorem ordinary_linear (K : Type u) [CommRing K] (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (h : Nat) (t : Fin d) :
    Linear (ordinaryIso K s hn hd h t).run := by
  constructor
  · intro x y
    funext z
    rw [ordinary_run,fill_add,project_add]
    rfl
  · intro a x
    funext z
    rw [ordinary_run,fill_scale,project_scale]
    rfl

def ordinaryMatrix (K : Type u) [CommRing K] (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (h : Nat) (t : Fin d) :
    SpareCopies.Iso K (OrdGrid s n hd h t) :=
  (ordinaryIso K s hn hd h t).matrix (ordinary_linear K s hn hd h t)

end ThinMatmul.ReaderResidue
