import SeedSchedules
import WindowArrange
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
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
attribute [local csimp] Cut.join_eq box_eq

def blank (f : Layout u I F) (z : Adaptive) (w : State s c) : Actions f :=
  fun p => ⟨⟨p.2.join,p.2.join_score,
    iso (frame (D u p.1) p.2.ps p.2.join (p.2.exact_size I) f),prepare_label _ _ _ _ _⟩,
    rfl,fun _ => ⟨z,_,w,fun _ _ => none⟩⟩

namespace Row
def assignHere (R : Row hm W G f B j (p::ps) c b)
    (ht : b = p.2.base+p.1.length) (pos : (strip ps).length = p.2.start)
    (sa : Schedule R.A)
    (run : ∀ a, {e : (R.node a).Rows I ≃ (R.node a).Outside I × p.2.Local //
                   e = (R.node a).inlet ht I}) :
    p.2.Assignment (R.boundary ht pos) := by
  let put : R.passive × p.2.Local → First I u.kept F :=
    fun x => (R.atRow x.1.1).put ((run x.1.1).val.symm (x.1.2,x.2))
  have pe : put = ⇑(R.insert ht) := by
    funext x
    simp only [put,(run x.1.1).property]
    rfl
  let get := fun x : R.passive => (p.2.join.symm (f.symm (put (x,p.2.point))).1).1
  have ge : get = (R.boundary ht pos).outside := by
    funext x
    unfold get
    rw [pe]
    have h := (R.boundary ht pos).word x p.2.point
    change (f.symm (R.insert ht _)).1 = _ at h
    rw [h,Equiv.symm_apply_apply]
  let custom : p.2.Boundary f R.passive :=
    ⟨⟨put,by rw [pe]; exact (R.insert ht).injective⟩,get,fun a t => by
      change (f.symm (put (a,t))).1 = _
      rw [pe,ge]
      exact (R.boundary ht pos).word _ _⟩
  have e : custom = R.boundary ht pos := by
    have emb : custom.put = (R.boundary ht pos).put := DFunLike.ext _ _ (congrFun pe)
    have out : custom.outside = (R.boundary ht pos).outside := ge
    exact (show ∀ a b : p.2.Boundary f R.passive, a.put = b.put → a.outside = b.outside →
      a = b from by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ rfl rfl;rfl) _ _ emb out
  exact e ▸ p.2.arrange custom (R.passiveRows sa)
end Row
end Front
end ThinMatmul.LiveChart
