import Adaptive
import ChainRoutePass
import LiveTickets

/-! A completed rank ticket can use every admissible completion
of the digit word and all final index values. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair)
open LiveCap (Site)
open Cut
noncomputable section
variable {n d s : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F} (v : Ticket z p)

abbrev monomials := Fin s → Fin (2^p.2.base)
abbrev fields := ∀ b j, Fin (p.2.returned v.code v.ranks b j)

def payload (x : p.2.SmallWord) (h : v.Fits x)
    (M : Fin s → Fin (2^p.2.base)) (U : v.fields) : p.2.Child v.code :=
  ⟨v.ranks,x,v.read h,M,U⟩

def send (m : ℕ) (x : p.2.SmallWord) (h : v.Fits x) :
    ((Fin s → Fin (2^p.2.base)) × v.fields) ↪ p.2.Local :=
  ⟨fun y => p.2.target v.code m (v.payload x h y.1 y.2),by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have f := (p.2.target v.code m).injective e
    exact Prod.ext (congrArg Child.monomial f) (eq_of_heq (Child.mk.inj f).2.2.2)⟩

theorem word (m : ℕ) (x : p.2.SmallWord) (h : v.Fits x) (y) :
    (box (D u p.1) p.2.ps (v.send m x h y)).1 = x :=
  p.2.target_word v.code m (v.payload x h y.1 y.2)

end
end ThinMatmul.LiveChart.Ticket
