import WindowBook
import SeedOrder
import SeedScreen
import SeedArrange
import Progress
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open PackedHistory (Batch Rank Policy execute numbers empty)
open ThinMatmul.Dyadic (Pair level)
open RunClock (Counts State)
open ClockPlan (finish)
open Adaptive (cfg)
open ReaderPolicy.DyadicBlock (itinerary)
open BlockVariance (parts)
open Population (ell)
variable {z : Adaptive} {c : Counts} {a : RunClock.Config} {l : List Batch}
  {ps : List (Piece u F)} {p : Piece u F} {o : Cut.Order u F}
open LiveCap (Stamp steps)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
variable {es ts : List Stamp} {ls : List ℕ} {e : Stamp}

open PackedBranch.Parallel (Flow)
open LiveCap.Inventory (Board Mapped baseWidths)
variable {W : Dots} {b : ℕ}

open VectorBranch (Fixed fixed_cut)
open LiveCap.Inventory (Waiting Exposed)
open Front (Position Exits)
open Front.Position (enter advance entered spectator)
variable {f : Layout u I F} {B : Book z o} {j : History (jobs.map Job.batch)}
  {lo : ℕ}

namespace Front
variable {A : Type}

attribute [local csimp] eq_inlet

def engine (hm : 0 < m) (W : Dots) (G : Shapes s) (f : Layout u I F) (B : Book z o) :
    Row.Engine hm W G f B where
  progress R ht := R.progress ht
  move R _ D ord pos := R.move D ord pos
  boundary R ht pos sa := R.assignHere ht pos sa (fun a => ⟨(R.node a).inlet ht I,rfl⟩)
  blank := blank f z

end Front

attribute [local csimp] layout_eq chunk_eq ChainRows.Runtime.updates LiveCap.Computed.Storage.returned_compiled

def selectedBlock (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q)
    {x : Pools} (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x) (I : ℕ) (hI : 0 < I)
    (source : Σ o : Cut.Order u F, {B : Book z o // Auth z o B q}) :
    Space.TrimmedBlock n d (Flow.Crop.reader (LiveCap.Inventory.select hm u.hn z)) I pos q ok := by
  let o := source.1
  let B := source.2.val
  let hi := Nat.log 2 (G ⟨0,u.hs⟩).x + u.chunk.length
  have t : Heights (Nat.log 2 (G ⟨0,u.hs⟩).x) hi o.seq.reverse := by
    obtain ⟨lo,h,sz,back,test⟩ := heights mark o
    have top := (sz ⟨0,u.hs⟩).symm.trans ((intervalH mark).2 ⟨0,u.hs⟩)
    have eq : h = hi := Nat.pow_right_injective (by decide : 1 < 2) top
    rw [← eq,back,Nat.log_pow (by decide : 1 < 2)]
    exact test
  exact Front.witness hm mark B source.2.property (intervalH mark).2 pos ok I hI t
    (Front.engine hm _ G (layout o I z) B)

def recoverBook (u : Site n d s jobs V) (mark : LiveCap.Marked (cfg n z) u.chunk q) :
    Σ o : Cut.Order u F, {B : Book z o // Auth z o B q} :=
  let line := chronology mark
  ⟨line.val, canonicalBook mark line.val line.property⟩

def rendered (hm : 0 < m) (u : Site n d s jobs V) (mark : LiveCap.Marked (cfg n z) u.chunk q)
    {x : Pools} (pos : 0 < n^50) (ok : Pooled jobs (n^50) V x) (I : ℕ) (hI : 0 < I) :
    Space.TrimmedBlock n d (Flow.Crop.reader (LiveCap.Inventory.select hm u.hn z)) I pos q ok :=
  selectedBlock hm mark pos ok I hI (recoverBook u mark)
end ThinMatmul.LiveChart
