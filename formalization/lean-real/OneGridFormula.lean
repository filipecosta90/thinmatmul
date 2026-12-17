import ShortGrouping
import LinearConstruction

/-! A square formula given as the sum of its rectangular tiles.
The only new first form introduced by padding is the constant zero. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5500
namespace ThinMatmul.OneGrid
open ScanCircuit MultiTensor GroupedRect FiniteFormula
open Copies (combine major minor join_split sum_blocks)
open Real Filter ShortListScale
noncomputable section
universe w
variable {K : Type w} [Field K] {N a b k u v e : ℕ} {Q : Type}

abbrev Plan (K : Type w) [Field K] (a b k e : ℕ) (Q : Type) :=
  Recipe K a b k (Grid a b ⊕ Fin e) Q

def left (X : Grid N N → K) (i : Fin u) (j : Fin v) (p : Grid a b) :=
  Recipe.extend X (combine i p.1,combine j p.2)

def right (Y : Grid N k → K) (j : Fin v) (p : Grid b k) :=
  Recipe.extend Y (combine j p.1,p.2)

variable (G : Plan K a b k e Q)

def first (X : Grid N N → K) (i : Fin u) (j : Fin v) (q : Grid a b ⊕ Fin e) :=
  ScanCircuit.dot (grid a b).entries G.first q (left X i j)

def tile (X : Grid N N → K) (Y : Grid N k → K) (i : Fin u) (j : Fin v) (o : Grid a k) :=
  sumOn G.wires.entries fun q => G.decode o q *
    (first G X i j (G.key q) * ScanCircuit.dot (grid b k).entries G.right q (right Y j))

def product (ha : 0 < a) (h : N ≤ u*a) (v : ℕ) (X : Grid N N → K) (Y : Grid N k → K)
    (o : Grid N k) :=
  let row := Fin.castLE h o.1
  sumOn (List.finRange v) fun j => tile G X Y (major ha row) j (minor ha row,o.2)

theorem correct (ok : G.Correct) (ha : 0 < a) (h : N ≤ u*a) (m : N ≤ v*b)
    (X : Grid N N → K) (Y : Grid N k → K) (o : Grid N k) :
    product G ha h v X Y o = sumOn (List.finRange N) (fun j => X (o.1,j)*Y (j,o.2)) := by
  have same (i : Fin u) (j : Fin v) (w : Grid a k) :
      tile G X Y i j w =
      sumOn (List.finRange b) (fun t => left X i j (w.1,t)*right Y j (t,w.2)) :=
    ok (left X i j) (right Y j) w
  simp only [product,same,left,right,join_split]
  let row := Fin.castLE h o.1
  let term := fun j : Fin (v*b) => Recipe.extend X (row,j) * Recipe.extend Y (j,o.2)
  refine (sum_blocks term).trans ?_
  let f := fun j : Fin N => X (o.1,j)*Y (j,o.2)
  refine Eq.trans ?_ ((Panel.total_fin (v*b)
    (fun j => if h : j < N then f ⟨j,h⟩ else 0)).trans (Panel.total_pad m f))
  apply MultiTensor.congr_sum
  intro j _
  by_cases hj : j.val < N <;> simp [term,row,Recipe.extend,hj,f]

def Ordinary :=
  ∀ i X, ScanCircuit.dot (grid a b).entries G.first (.inl i) X = X i

theorem entry (ok : Ordinary G) (X : Grid N N → K) (i : Fin u) (j : Fin v) (p : Grid a b) :
    first G X i j (.inl p) = left X i j p :=
  ok _ _
end
end ThinMatmul.OneGrid
