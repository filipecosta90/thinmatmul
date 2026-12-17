import LiveFactors

/-! Reading a clock uses only the split digits. The independent
monomial and shared-index axes, including the residue key, do not
occur in the class test. -/
namespace ThinMatmul.LiveChart
open ReaderResidue (Shape Digits)
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.DyadicBlock.Dual
open BlockVariance (Tuple)
open BlockVariance.Reader (Space roots)
open WindowShear (coordLabels)
open IntegralAlgebra
open ChainRows.Prefix.Machine.Live (Instructions applyProgram program)
noncomputable section
variable {n m b : ℕ} {ds : List ℕ} {K : Type} [Lean.Grind.CommRing K]

def raw (D : Digits n m) : (ps : List (Shape n)) → Tuple (bundle D ps) → Bits ℕ
  | [],_,_,_ => false
  | _::ps,i,t,0 =>
    let j := (combine D.moves (bundle D ps)).symm i
    let x := (labels D).symm j.1
    (List.finRange m).any fun k => decide (k.val=t) && (x k).fst
  | _::ps,i,t,r+1 =>
    let j := (combine D.moves (bundle D ps)).symm i
    raw D ps j.2 t r

theorem raw_at (D : Digits n m) (p : Shape n) (ps : List (Shape n))
    (x : Residues.Physical D.Labels (p::ps)) (t r : ℕ) :
    raw D (p::ps) (box D (p::ps) x).1 t r =
      match r with
      | 0 => (List.finRange m).any fun k => decide (k.val=t) && (x.1.1 k).fst
      | r+1 => raw D ps (box D ps x.2).1 t r := by
  change raw D (p::ps) (combine D.moves (bundle D ps)
    (labels D x.1.1,(box D ps x.2).1)) t r = _
  cases r <;> simp only [raw,Equiv.symm_apply_apply]

theorem bits (K : Type) [Lean.Grind.CommRing K] (hn : 2 ≤ n) (hr : 2^b ≤ n)
    (ps : List (Shape n)) (x : Residues.Keys ps)
    (i : Space (make K b ds hn hr (Residues.shapes ps x))) :
    let D := Dual.alphabet b ds hr
    let v := (Residues.split K b ds hn hr ps).put x i
    let l := make K b ds hn hr (Residues.shapes ps x)
    (clock l).bits (coordLabels (roots l) i) = raw D ps (box D ps v).1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    funext t r
    rw [raw_at]
    cases r with
    | zero => rfl
    | succ k => exact congrFun (congrFun (ih x.2 i.2) t) k

end
end ThinMatmul.LiveChart
