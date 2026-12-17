import ThinMatmul.ReaderResidueIso

/-!
# Exchange diagonals as linear matrices

The two axes in each fine residue have sizes u and a₁. On the
other side they occur in the opposite order. Swapping the axes
and reversing the fine residue put both maps on the same grid.
-/

namespace ThinMatmul.ReaderResidue
open Lean.Grind ThinMatmul.ReaderSwap
open ThinMatmul.SpareCopies (Linear plus scale)
universe u
variable {K : Type u} [CommRing K] {d h n : Nat} {s : Bool}

theorem read_scale {a b : Nat} (c : K) (x : Grid a b → K) (i j : Nat) :
    read (scale c x) i j = c * read x i j := by
  simp only [ReaderSwap.read,scale]
  split <;> first | split <;> grind | grind

theorem direction_scale (c : K) (x : Exchange K s n) :
    directions (scale c x) = fun z k => c * directions x z k := by
  funext z k
  simp only [directions,read_scale]
  grind

theorem quotient_scale (c : K) (x : ReaderSwap.Array K s n) :
    quotient (fun z k => c * x z k) = scale c (quotient x) := by
  funext t
  refine Eq.trans ?_ (Panel.through_total _ _ (fun y => c*y) (Semiring.left_distrib _)).symm
  apply Panel.total_congr
  intro j _
  unfold shifted
  split <;> first | split <;> grind | grind

theorem direction_linear : Linear (fun x : Exchange K s n => quotient (directions x)) := by
  constructor
  · intro x y
    exact (congrArg quotient (direction_add x y)).trans (quotient_add _ _)
  · intro c x
    exact (congrArg quotient (direction_scale c x)).trans (quotient_scale _ _)

abbrev ExGrid (s : Bool) (n : Nat) (hd : 0 < d) (h : Nat) (t : Fin d) :=
  Fine hd h t × Grid (n+1) (a1 s n)

def exInput (K : Type u) (s : Bool) (n : Nat) (hd : 0 < d) (h : Nat) (t : Fin d) :
    Iso (ExGrid s n hd h t → K) (Fine hd h t → QuotientRows K s n) where
  run x r z := x (r,z)
  undo x z := x z.1 z.2
  left _ := rfl
  right _ := rfl

def exOutput (K : Type u) (s : Bool) (n : Nat) (hd : 0 < d) (div : d ∣ h) (t : Fin d) :
    Iso (ExGrid s n hd h t → K) (Fine hd h t.rev → Exchange K s n) where
  run x r z := x (restoreIndex hd div t r,z.2,z.1)
  undo y z := y (reverseIndex hd div t z.1) (z.2.2,z.2.1)
  left x := by
    funext z
    exact congrArg x (Prod.ext (Subtype.ext (Fin.rev_rev _)) rfl)
  right y := by
    funext r z
    exact congrFun (congrArg y (Subtype.ext (Fin.rev_rev _))) z

def exchangeIso (K : Type u) [CommRing K] (s : Bool) (hn : 0 < n)
    (hd : 0 < d) (div : d ∣ h) (t : Fin d) :
    Iso (ExGrid s n hd h t → K) (ExGrid s n hd h t → K) :=
  ((exInput K s n hd h t).thenDo ((exchangeParts K s hn hd div).block t)).thenDo
    (exOutput K s n hd div t).inverse

theorem exchange_undo (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) (t : Fin d)
    (x : ExGrid s n hd h t → K) (z : ExGrid s n hd h t) :
    (exchangeIso K s hn hd div t).undo x z =
      quotient (directions (second := s) (n := n) (fun i => x (z.1,i.2,i.1))) (z.2.1,z.2.2.rev) := by
  have e : restoreIndex hd div t (reverseIndex hd div t z.1) = z.1 := Subtype.ext (Fin.rev_rev _)
  change quotient (directions (second := s) (n := n)
    (fun i => x (restoreIndex hd div t (reverseIndex hd div t z.1),i.2,i.1))) _ = _
  rw [e]

theorem exchange_linear (K : Type u) [CommRing K] (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) (t : Fin d) :
    Linear (exchangeIso K s hn hd div t).undo := by
  constructor
  · intro x y
    funext z
    rw [exchange_undo]
    unfold plus
    rw [exchange_undo,exchange_undo]
    exact congrFun (direction_linear (s := s) (n := n) |>.add
      (fun i => x (z.1,i.2,i.1)) (fun i => y (z.1,i.2,i.1))) _
  · intro c x
    funext z
    rw [exchange_undo]
    unfold scale
    rw [exchange_undo]
    exact congrFun (direction_linear (s := s) (n := n) |>.mul c (fun i => x (z.1,i.2,i.1))) _

def exchangeMatrix (K : Type u) [CommRing K] (s : Bool)
    (hn : 0 < n) (hd : 0 < d) (div : d ∣ h) (t : Fin d) :
    SpareCopies.Iso K (ExGrid s n hd h t) :=
  (exchangeIso K s hn hd div t).matrixOfUndo (exchange_linear K s hn hd div t)

end ThinMatmul.ReaderResidue
