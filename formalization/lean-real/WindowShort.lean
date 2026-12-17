import ThinMatmul.PackedBranchEntries

/-! Evaluate a routed column without enumerating either old widths or the
entire cell box. The cropped tail is zero. A live column uses exactly one
reader permutation and a sum over the base copies. -/
set_option autoImplicit false
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch.Parallel MultiTensor ReaderSwap
open ScanCircuit (sumOn)
variable {R : Type} [Lean.Grind.CommRing R] {s : Bool} {n v w L : Nat}

def short (hn : 0 < n) (ready : Ready s n v) (_crop : v ≤ w)
    (F : Copy s n → Copy s n → R) (W : Cell (n+1) (p s n) L → R)
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :=
  if h : z.2.val < v then
    let t := ReaderSwap.route hn ready (z.1,⟨z.2.val,h⟩)
    let y := coordinate hn t.1
    sumOn (allCopies s n) (fun i => W (i.1,i.2,k) * F i y) * delta j t.2
  else 0

theorem short_eq (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → R) (W : Cell (n+1) (p s n) L → R)
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w) :
    short hn ready crop F W j k z = column hn ready crop F W j k z := by
  unfold short
  split
  next h =>
    let q := (z.1,(⟨z.2.val,h⟩ : Fin v))
    let t := ReaderSwap.route hn ready q
    let e := column_at hn ready crop F W j k (coordinate hn t.1,t.2)
    have a : unrouted hn ready crop (coordinate hn t.1,t.2) = z :=
      unrouted_eq hn ready crop q
    rw [a] at e
    exact e.symm
  next h => exact (column_tail hn ready crop F W j k z (Nat.le_of_not_gt h)).symm

end ThinMatmul.IntegralAlgebra.Recover
