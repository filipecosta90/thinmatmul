import ThinMatmul.PackedBranchUpperOff

/-!
# Ordinary diagonal entries in the residue grid

On the first move the restriction uses the ordinary isomorphism.
On the second move it uses the transposed entries of its inverse.
Rows and columns below share one repetition and one fine residue.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Ready Copy ordinary_ne_pivot project synthesis)
open ThinMatmul.ReaderResidue (pos samples sample OrdGrid ordinaryIso ordinaryInput
  ordinaryUnit fillChild fillParent)
open ThinMatmul.Copies (combine major minor)
universe u
variable {K : Type u} [CommRing K] {h n w d a b c v : Nat} {hd : 0 < d} {t : Fin d}

theorem first_project (hn : 0 < n) (x : ReaderSwap.Array K false n)
    (i : Fin (ReaderSwap.a0 false n)) (k : Fin (n+1)) :
    project hn x (ReaderSwap.ordinary hn i) k = x (ReaderSwap.ordinary hn i) k := by
  have zero : ReaderSwap.directions (ReaderSwap.atPivot hn x) (ReaderSwap.ordinary hn i) k = 0 := by
    apply Classical.byContradiction
    intro nz
    rcases ReaderSwap.supported hn _ _ _ nz with ⟨j,e⟩ | ⟨e,_⟩
    · exact ordinary_ne_pivot hn i j e.symm
    · contradiction
  rw [project,zero]
  grind

theorem at_child (K : Type u) [CommRing K] (x : OrdGrid false n hd h t) :
    fillChild hd t (delta (K:=K) x) x.1 = ordinaryInput (n:=n)
      (delta (combine x.2.2.1 x.2.2.2,x.2.1)) := by
  apply Subtype.ext
  funext i j m
  simp only [fillChild,ordinaryInput]
  split
  · rename_i hm
    change delta (I:=OrdGrid false n hd h t) x (x.1,i,j,⟨m,hm⟩) =
      delta (I:=Fin ((p false n+1)*n) × Fin (n+1)) (K:=K)
        (combine x.2.2.1 x.2.2.2,x.2.1) (combine j ⟨m,hm⟩,i)
    simp only [delta,Prod.ext_iff,combine_same]
    grind
  · rfl

theorem first_ordinary (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (ready : Ready false n v) (crop : v ≤ w) (j : Fin v)
    (x z : OrdGrid false n hd h t) (same : x.1 = z.1) :
    (((firstMove K hn hh size).wired hn ready crop).step false).maps.right
        (returnedAt hn ready false j x.2.1 x.2.2.1 (atDegree x.1.val x.2.2.2))
        (here (Nat.succ_mul n h).symm z.1.val z.2.1,unrouted hn ready crop
          (ReaderSwap.ordinary hn (combine z.2.2.1 z.2.2.2),j)) =
    (ordinaryIso K false hn hd h t).run (delta x) z := by
  rw (config := {transparency := .default}) [ReaderResidue.ordinary_run,← same,first_project,at_child]
  exact ordinary_column hn hh size ready crop j x.1.val x.2.1 x.2.2.1 x.2.2.2 z.2.1 _

def ordinaryPlace (z : OrdGrid true n hd h t) : ReaderResidue.Local true false n :=
  (combine z.2.2.1 z.2.2.2,z.2.1)

theorem at_parent (K : Type u) [CommRing K] (hn : 0 < n) (z : OrdGrid true n hd h t) :
    fillParent hn hd t (delta (K:=K) z) z.1 = (ordinaryUnit K hn (ordinaryPlace z)).1 := by
  apply Subtype.ext
  funext y k
  simp only [fillParent,ordinaryUnit,ordinaryPlace]
  split
  · rename_i mem
    have iff : y = ReaderSwap.ordinary hn (second:=true) (combine z.2.2.1 z.2.2.2) ↔
        z.2.2.1 = major hn (ReaderResidue.ordinal hn y mem) ∧
        z.2.2.2 = minor hn (ReaderResidue.ordinal hn y mem) := by
      constructor
      · intro e
        subst y
        rw (config := {transparency := .default}) [ReaderResidue.ordinal_at,
          Copies.major_combine,Copies.minor_combine]
        exact ⟨rfl,rfl⟩
      · rintro ⟨e₁,e₂⟩
        rw (config := {transparency := .default}) [e₁,e₂,Copies.join_split,ReaderResidue.ordinal_spec]
    simp only [delta,Prod.ext_iff,iff]
    grind
  · rename_i ne
    have neq : y ≠ ReaderSwap.ordinary hn (second:=true) (combine z.2.2.1 z.2.2.2) :=
      fun e => ne (e.symm ▸ List.getElem_mem _)
    simp [neq]

theorem decode_ordinary {L : Nat} (hn : 0 < n) (hh : 0 < h) (e : L = (n+1)*h)
    (z : OrdGrid true n hd h t) (i : Fin (n+1)) (l : Fin (p true n+1)) (k : Fin n) :
    let y := ReaderSwap.ordinary (second:=true) hn (ordinaryPlace z).1
    let X := unit (K:=K) (y.1,y.2,here e z.1.val z.2.1)
    decode hn hh (s:=true) X i l (pos z.1.val k.val) =
      (ReaderSwap.firstInv hn (fillParent hn hd t (delta z) z.1)).val i l k.val := by
  intro y X
  have basis : gather true z.1.val X = (ordinaryUnit K hn (ordinaryPlace z)).1.val :=
    gather_basis K e z.1.val z.2.1 y
  have step : (coordinates hn (gather true z.1.val X)).1 = fillParent hn hd t (delta z) z.1 := by
    rw [at_parent,basis]
    apply Subtype.ext
    let O := (ordinaryUnit K hn (ordinaryPlace z)).1
    change ReaderSwap.project hn O.val = O.val
    have clear : ReaderSwap.atPivot hn O.val = fun _ => 0 := funext O.property
    funext g b
    simp only [project,clear,ReaderSwap.directions,ReaderSwap.read]
    grind
  have read := unweave hh
    (fun r => (ReaderSwap.lowerInv hn (coordinates hn (gather true r X))).1.val) z.1.val i
  refine (congrFun (congrFun read l) k.val).trans ?_
  exact congrArg (fun o => (ReaderSwap.firstInv hn o).val i l k.val) step

theorem second_ordinary (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (ready : Ready true n v) (crop : v ≤ w) (j : Fin v)
    (x z : OrdGrid true n hd h t) (same : x.1 = z.1) :
    let e : b+h+a = (n+1)*h := by rw [Nat.succ_mul,← size]; omega
    (((secondMove K hn hh size).wired hn ready crop).step false).maps.out
        (returnedAt hn ready false j x.2.1 x.2.2.1 (Fin.cast size.symm (atDegree x.1.val x.2.2.2)))
        (here e z.1.val z.2.1,unrouted hn ready crop
          (ReaderSwap.ordinary hn (combine z.2.2.1 z.2.2.2),j)) =
    (ordinaryIso K true hn hd h t).undo (delta z) x := by
  intro e
  let y := ReaderSwap.ordinary (second:=true) hn (ordinaryPlace z).1
  refine (second_at (K:=K) hn hh size ready crop false j x.2.1 x.2.2.1
    (Fin.cast size.symm (atDegree x.1.val x.2.2.2)) (here e z.1.val z.2.1) y).trans ?_
  refine (class_ordinary hn _ (ordinaryPlace z).1).trans ?_
  rw [second_get]
  change decode hn hh (s:=true) (unit (K:=K) (y.1,y.2,here e z.1.val z.2.1))
    x.2.1 x.2.2.1 (pos x.1.val x.2.2.2.val) =
    (ReaderSwap.firstInv hn (fillParent hn hd t (delta z) x.1)).val x.2.1 x.2.2.1 x.2.2.2.val
  rw [same]
  exact decode_ordinary hn hh e z x.2.1 x.2.2.1 x.2.2.2

end ThinMatmul.PackedBranch.Parallel
