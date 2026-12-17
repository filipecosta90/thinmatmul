import Adaptive
import LiveSegment
import LivePathSize
import ChainRouteExit

/-! Cut off a whole physical window, for arbitrary ticket ranks. -/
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

theorem Ticket.residual (T : Ticket z p)
    (x : Board s n k (stamps n p.1 ++ flat ps) V)
    (mapped : Mapped (cfg n z) (stamps n p.1) (ps.map (fun p => stamps n p.1)) x f)
    (clock : policyPair (natural q.policy) = clockAt (cfg n z) (p::ps) T.state)
    (size : ∀ i, (F i).x = 2^(p.2.base+p.1.length)) :
    ∃ (U : Dots) (y : Board s n k (flat ps) U)
      (jobs' : List Job) (F' : Shapes s) (q' : Plan s jobs' F' G)
      (g : Flow (K hm) s W q' U),
      Path z x f (stamps n p.1) T.reader T.ranks y g ∧
        Mapped (cfg n z) [] (ps.map (fun p => stamps n p.1)) y g ∧
        policyPair (natural q'.policy) =
          clockAt (cfg n z) ps (after (cfg n z) (ticks p) T.state T.ranks) ∧
        ∀ i, (F' i).x = 2^p.2.base := by
  have seg := prefix_window (cfg n z) p ps T.state T.ranks (Q:=natural q.policy) clock
  obtain ⟨U,y,jobs',F',q',g,path,next,eq⟩ := mapped.path_at seg T.stamps_length
  exact ⟨U,y,jobs',F',q',g,path,next,eq,T.exit_size path size⟩

theorem renew_mapped {es rs : List Stamp} {ws : List (List Stamp)}
    {x : Board s n (k+1) es V} (mapped : Mapped (cfg n z) [] (rs::ws) x f) :
    Mapped (cfg n z) rs ws (fun i => renew (x i)) f := by
  cases mapped
  assumption

end
end ThinMatmul.LiveChart
