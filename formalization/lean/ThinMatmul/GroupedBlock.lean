import ThinMatmul.GroupedVectorPorts

/-! Package a cropped rectangular computation with its actual networks,
so an asymptotic estimate can quantify over executable grouped circuits. -/
namespace ThinMatmul.GroupedRect
open Lean.Grind ScanCircuit
universe w
variable {K : Type w} [CommRing K] {N M L : Nat}

structure BlockProgram (K : Type w) [CommRing K] (N M L : Nat) : Type (w+1) where
  A : Type
  Q : Type
  keyEq : DecidableEq A
  wireEq : DecidableEq Q
  a : Nat
  b : Nat
  k : Nat
  u : Nat
  v : Nat
  m : Nat
  formula : Recipe K a b k A Q
  nets : formula.Networks u v
  plan : Panel.Plan u v m
  panel : Panel.Fast K plan
  positive : 0 < m
  wide : 0 < u
  rows : N ≤ a*u
  inner : M ≤ b*v
  width : L ≤ k

namespace BlockProgram
variable (p : BlockProgram K N M L)
def work := letI := p.keyEq; p.formula.work p.nets p.panel
def products := letI := p.keyEq; p.formula.products p.plan

def eval (X : Fin N → Fin M → K) (Y : Fin M → Fin L → K) (i : Fin N) (l : Fin L) :=
  letI := p.keyEq
  letI := p.wireEq
  p.formula.crop p.nets p.panel p.positive p.wide p.rows p.width
    (fun w => X w.1 w.2) (fun w => Y w.1 w.2) (i,l)

def Correct := ∀ X Y i k, p.eval X Y i k =
    sumOn (List.finRange M) (fun j => X i j * Y j k)

theorem correct (ok : p.formula.Correct) (valid : p.panel.Valid) : p.Correct := by
  letI := p.keyEq
  letI := p.wireEq
  intro X Y i k
  exact p.formula.crop_correct p.nets p.panel p.positive p.wide p.rows p.width
    (fun w => X w.1 w.2) (fun w => Y w.1 w.2) valid ok p.inner (i,k)

end BlockProgram
end ThinMatmul.GroupedRect
