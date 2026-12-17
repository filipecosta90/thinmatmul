import ProgressTrail
import MarkReader
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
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

structure Refresh (ps : List (Piece u F₀)) (f : Flow (K hm) s W q V)
    (y : Board s n ps.length (flat ps) V) (z : Adaptive) where
  x : Board s n (ps.length-1) (flat ps) V
  free : ps ≠ [] → ∀ i, (x i).w = baseWidths n s
  live : Mapped (cfg n z) ((pages ps).headD []) (pages ps).tail x f
  carry : ∀ (I : ℕ) (r : First I V F), selected z x r = selected z y r
  prev : ∀ i, (x i).P → (y i).P
  prev_eq : ∀ i (a : Fin (V i)), prev i (((x i).addr.symm a).1) = ((y i).addr.symm a).1

def refresh (ps : List (Piece u F₀)) (y : Board s n ps.length (flat ps) V)
    (mapped : Mapped (cfg n z) [] (pages ps) y f) : Refresh ps f y z := by
  cases ps with
  | nil => exact ⟨y,fun h => False.elim (h rfl),mapped,(fun _ _ => rfl),(fun _ => id),fun _ _ => rfl⟩
  | cons p ps =>
    exact ⟨fun i => renew (y i),fun _ _ => rfl,renew_mapped mapped,(fun _ _ => rfl),(fun _ => Prod.fst),fun _ _ => rfl⟩

structure Arrived (N : Front hm z W G (p::ps) c b)
    (w : History ((cfg n z).batches (ticks p) c))
    (ht : b = p.2.base+p.1.length) where
  turn : N.Turn w
  exits : Exits turn
  pass : ∀ {I} {f : Layout u I F₀} (B : Position f N) (hI : 0 < I)
    (a : p.2.Pass f) (o : N.Outside I ↪ p.2.Other I), Passes ht turn exits B hI a o

attribute [local csimp] LiveCap.Computed.route_policy Ticket.eq_reader
def arrive (N : Front hm z W G (p::ps) c b)
    (w : History ((cfg n z).batches (ticks p) c))
    (ht : b = p.2.base+p.1.length) : Arrived N w ht := by
  have first : ∀ i, (N.row i).w = baseWidths n s := N.fresh (List.cons_ne_nil _ _)
  have size : ∀ i, (N.src i).x = 2^(p.2.base+p.1.length) :=
    fun i => (N.size i).trans (by rw [ht])
  let J := N.ticket w
  let next := after (cfg n z) (ticks p) N.state w
  have seg := prefix_window (cfg n z) p ps N.state w (Q:=natural N.plan.policy) N.policy
  let a := J.trail (stamps n p.1) (LiveCap.Inventory.Inside.initial z N.row)
    N.flow J.reader w (natural ((cfg n z).policy (ps.flatMap ticks) next)) N.live seg J.stamps_length
    (J.initial_position N.row first size) J.begin_tick
  let x := refresh ps a.board a.mapped
  let T : N.Turn w := ⟨⟨next,a.target,a.rest,a.src,a.plan,a.flow,x.x,J.exit_size a.path size,
    x.free,x.live,a.clock⟩,rfl,a.board,a.path,x.prev,x.prev_eq,x.carry⟩
  let e : Exits T := J.closed a.last a.final
  refine ⟨T,e,?_⟩
  intro I f B hI pass o chart issued sched y v r sim
  have eq := a.runs pass hI o (Position.enter ht B) chart issued sched
    (N.inlet ht I).toEmbedding (outlet T e I) (J.open_spots m I N.row first size)
    (J.close_spots m I a.last a.final T.path.sweep first T.next.size) y v r sim
  erw [inlet_put ht B,← List.range_eq_range'] at eq
  exact eq

end Front
end ThinMatmul.LiveChart

