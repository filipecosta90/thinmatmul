import Adaptive
import LiveFront
import LiveTicketPath

/-! Step a front through one full ticket. Exactly one shared tuple
is brought forward when further windows remain. -/
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory (Board Mapped Path stamps baseWidths renew policyPair)
open Cut (Piece)
open PackedLink (natural)
noncomputable section
variable {m n d s k : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
open RunClock (Counts)
open PackedHistory (History)
open PackedBranch (returned)
open IntegralAlgebra.VectorBranch
open LiveCap.Inventory (Deck)
namespace Front
variable {c : Counts} {b : ℕ}

private theorem replenish {y : Board s n ps.length (flat ps) V}
    (mapped : Mapped (cfg n z) [] (pages ps) y f) :
    ∃ x : Board s n (ps.length-1) (flat ps) V,
      (ps ≠ [] → ∀ i, (x i).w = baseWidths n s) ∧
      Mapped (cfg n z) ((pages ps).headD []) (pages ps).tail x f ∧
      (∀ (I : ℕ) (r : First I V F), selected z x r = selected z y r) ∧
      ∃ prev : ∀ i, (x i).P → (y i).P,
       ∀ i (a : Fin (V i)), prev i (((x i).addr.symm a).1) = ((y i).addr.symm a).1 := by
  cases ps with
  | nil => exact ⟨y,fun h => False.elim (h rfl),mapped,(fun _ _ => rfl),(fun _ => id),fun _ _ => rfl⟩
  | cons p ps =>
    exact ⟨fun i => renew (y i),fun _ _ => rfl,renew_mapped mapped,(fun _ _ => rfl),(fun _ => Prod.fst),fun _ _ => rfl⟩

theorem turn (N : Front hm z W G (p::ps) c b)
    (w : History ((cfg n z).batches (ticks p) c))
    (eq : b = p.2.base+p.1.length) : Nonempty (N.Turn w) := by
  have height : ∀ i, (N.src i).x = 2^(p.2.base+p.1.length) := by rw [← eq]; exact N.size
  obtain ⟨U,y,jobs',F',q',g,path,next,policy,size⟩ :=
    (N.ticket w).residual (ps:=ps) (k:=ps.length) N.row N.live N.policy height
  obtain ⟨x,free,live,carry,prev,prev_eq⟩ := replenish (ps:=ps) (y:=y) next
  exact ⟨⟨⟨after (cfg n z) (ticks p) N.state w,U,jobs',F',q',g,x,size,free,live,policy⟩,
    rfl,y,path,prev,prev_eq,carry⟩⟩

end Front

end
end ThinMatmul.LiveChart
