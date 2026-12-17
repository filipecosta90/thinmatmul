import BorderRestart
import GlobalBorderScript

/-! Finite hypotheses for one interpolation root. The chunks
are chronological, while the lists inside Tail.Jobs have the reverse
orientation used for constructing an interpolation root. -/
set_option autoImplicit false
noncomputable section
namespace ThinMatmul.Border.Paired
open Real

abbrev Chunks := List (Tail.Jobs × ℕ)
inductive Groups (r : ℕ) : ℕ → ℕ → Chunks → Prop
  | nil (a : ℕ) : Groups r a a []
  | cons {a b c J : ℕ} {l : List Dyadic.Pair} {jobs : Tail.Jobs} {g : Chunks}
      (part : Dyadic.Path l b c) (times : jobs.map Prod.fst = Dyadic.times ℝ l)
      (max : ∀ p ∈ l, p.u ≤ r) (cost : (jobs.map Prod.fst).sum ≤ J)
      (tail : Groups r a b g) : Groups r a c ((jobs,J)::g)

def code (g : Chunks) := g.flatMap (fun u => Tail.moves u.1)
def spent (g : Chunks) := (g.map Prod.snd).sum
def drift (F q : ℕ) := q * (logb 2 F + 7)

structure Setup (n F H B r I q : ℕ) (τ δ : ℝ) (L U : Gains)
    (jobs : Tail.Jobs) (g : Chunks) : Prop where
  fine : 4 ≤ F
  divide : F ∣ H
  cap : 2*r + 2 ≤ H
  tau : 0 ≤ τ
  small : τ ≤ 1
  positive : 0 ≤ δ
  groups : Groups r 1 (2^n) g
  moves : code g = Tail.moves jobs
  quantity : F*Grid.capacity F H ≤ I*survival F τ ^ q
  room : ∀ d ∈ g, 2*(((Tail.moves d.1).length:ℝ)+1)*F*
    (2:ℝ)^(4*d.2*(1+logb 2 (2*r+2:ℝ))) ≤ H
  rate : ∀ d ∈ g, (2:ℝ)^(-(d.2:ℝ))+3*((F:ℝ)*B+1)^3*τ ≤ δ
  cover : ∀ i, 2*logb 2 H + drift F q ≤ L i
  limit : ∀ i, U i + drift F q + 4*spent g ≤ B

def Sizes (V : Box) (L U : Gains) : Prop :=
  ∀ i, 0 < V i ∧ L i ≤ logb 2 (V i) ∧ logb 2 (V i) ≤ U i

end ThinMatmul.Border.Paired
