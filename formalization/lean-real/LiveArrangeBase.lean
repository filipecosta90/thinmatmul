import Adaptive
import LiveInPlaceStep
import ChainRouteInject
namespace ThinMatmul.LiveChart
open PackedBranch (Job Shapes Dots Plan Layout)
open PackedBranch.Parallel (Method Flow Split)
open IntegralAlgebra (K)
open ThinMatmul.Dyadic (Pair level)
open Adaptive (cfg)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Cut (Piece)
open PackedHistory (Policy History Batch Rank)
noncomputable section
variable {m n d s k I t : ℕ} {hm : 0 < m} {z : Adaptive}
    {jobs₀ jobs : List Job} {F₀ F G : Shapes s} {A V W : Dots}
    {u : Site n d s jobs₀ A} {p : Piece u F₀} {ps : List (Piece u F₀)}
    {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
    {A₀ : Dots} {e : Stamp} {es ts : List Stamp}
    {x : Board s n k (stamps n p.1 ++ ts) A₀} {y : Board s n k (es ++ ts) V}
    {j : Job} {method : Method (K hm) j}
namespace Ticket
variable (T : Ticket z p) (b : Inside z x es y)

def indices (v : First I V F) (w : Bool) (i : Fin s) : ℕ :=
  if w then ((b.back I F v).2.2.2.1 i).val else ((b.back I F v).2.2.1 i).val

theorem inject_back (u v : First I V F) (eq : (b.back I F u).1 = (b.back I F v).1)
    (same : (b.back I F u).2.1 = (b.back I F v).2.1) (mono : u.val.2.2.2 = v.val.2.2.2)
    (dots : indices b u = indices b v) : u = v := by
  apply (b.back I F).injective
  refine Prod.ext eq (Prod.ext same (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact funext fun i => Fin.ext (congrFun (congrFun dots false) i)
  · exact funext fun i => Fin.ext (congrFun (congrFun dots true) i)
  exact funext fun i => Fin.ext (congrFun mono i)

theorem unique_spots (ok : T.InPlace b t F)
    {old new : First I V F ↪ Waiting I x × p.2.Local}
    (h : T.Spots b m t old) (g : T.Spots b m t new) : old = new := by
  apply Function.Embedding.ext
  intro v
  exact Prod.ext ((h v).1.trans (g v).1.symm)
    (at_unique (InPlace.bound T b ok) (h v).2 (g v).2)

theorem arrange_with (I : ℕ)
    (available : ∀ v : First I V F, ∃ l, T.At m t (b.back I F v).2.1
      v.val.2.2.2 (indices b v) l) :
    ∃ e : First I V F ↪ Waiting I x × p.2.Local, T.Spots b m t e := by
  choose point h using available
  have inj : Function.Injective (fun v => ((b.back I F v).1,point v)) := by
    intro u v eq
    obtain ⟨before,e⟩ := Prod.mk.inj eq
    have k := h u
    rw [e] at k
    obtain ⟨same,mono,dots⟩ := k.injective (h v)
    exact inject_back b u v before same mono dots
  exact ⟨⟨_,inj⟩,fun v => ⟨rfl,h v⟩⟩

theorem full_at (ok : T.InPlace b t F)
    {emb : First I V F ↪ Waiting I x × p.2.Local} (spots : T.Spots b m t emb)
    (q : Waiting I x) {d : Deck s (stamps n p.1)} {M : Fin s → ℕ}
    {U : Bool → Fin s → ℕ} {L : p.2.Local}
    (allowed : T.Allowed t d M U) (active : T.At m t d M U L) :
    ∃ a, emb a = (q,L) := by
  let u₀ : Fields (y 1).w := fun i => ⟨U false i,by
    have e := ok.2.1 false
    change (y 1).w = _ at e
    rw [e]
    exact allowed.2.2 _ _⟩
  let u₁ : Fields (y 2).w := fun i => ⟨U true i,by
    have e := ok.2.1 true
    change (y 2).w = _ at e
    rw [e]
    exact allowed.2.2 _ _⟩
  let R : Fields (MultiState.Shape.x ∘ F) := fun i => ⟨M i,by
    rw [Function.comp_apply,ok.2.2.1 i]
    exact allowed.2.1 _⟩
  obtain ⟨a,e⟩ := b.back_full F q d u₀ u₁ R ((InPlace.reach T b ok q d).mpr allowed.1)
  obtain ⟨passive,live⟩ := spots a
  have mono : a.val.2.2.2 = M :=
    funext fun i => congrArg Fin.val (congrFun (congrArg (fun v => v.2.2.2.2) e) i)
  rw [e] at passive
  rw [e,mono] at live
  have eq : (fun w i => if w then (u₁ i).val else (u₀ i).val) = U := by
    funext w i; cases w <;>rfl
  dsimp only at live
  rw [eq] at live
  exact ⟨a,Prod.ext passive (at_unique (InPlace.bound T b ok) live active)⟩

end Ticket
end
end ThinMatmul.LiveChart
