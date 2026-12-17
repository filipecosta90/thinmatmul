import Adaptive
import ChainRouteSlice
import LiveDebit

/-! At an arbitrary tick we retain the full physical label word,
the unreduced monomial degrees and both dot indices. The snapshot
uses a single canonical choice of reader history. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Adaptive (cfg)
open ReaderPolicy (ideal choice)
open ReaderPolicy.Shared (params)
open Cut
noncomputable section
variable {n d s : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    (T : Ticket z p)

def span : ℕ → Fin s → ℕ
  | 0,_ => 2^(p.2.base+p.1.length)
  | t+1,j => span t j - if h : t < (stamps n p.1).length then
      debit (stamps n p.1)[t] (choice 0 T.reader T.ranks j.val t) else 0

def Earlier (t : ℕ) (d : Deck s (stamps n p.1)) : Prop :=
  ∀ i < t, ∀ f, ideal T.reader T.ranks [] i = some f → ∀ j, f.reads 0 j →
    (classes _ d i j = true ↔ j ∈ T.got[i]?.getD [])

def widths (t : ℕ) :=
  profile n s T.reader (params (D u p.1)) T.ranks t

def At (m t : ℕ) (d : Deck s (stamps n p.1)) (M : Fin s → ℕ) (U : Bool → Fin s → ℕ)
    (x : p.2.Local) : Prop :=
  let a := (p.2.parts m).get x
  let S := p.2.make m a.1 T.code
  (box (D u p.1) p.2.ps x).1 = grid p d ∧
    S.Image (S.canonical T.ranks) T.ranks t a.2 M U

def Allowed (t : ℕ) (d : Deck s (stamps n p.1)) (M : Fin s → ℕ) (U : Bool → Fin s → ℕ) : Prop :=
  T.Earlier t d ∧ (∀ i, M i < T.span t i) ∧ (∀ b i, U b i < T.widths t b i)

end
end ThinMatmul.LiveChart.Ticket
