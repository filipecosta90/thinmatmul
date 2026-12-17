import Adaptive
import LiveSpots
import LiveBack
import ChainRouteExit
import LiveDebit

/-! Along a ticket, reaching a pair of pasted decks means exactly
that every earlier active class is correct. No constraint is imposed
on the remaining slots, on either width or on the passive digits. -/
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

def InPlace (t : ℕ) (F : Shapes s) :=
  b.pre.length = t ∧
  (∀ w, (y (if w then 2 else 1)).w = T.widths t w) ∧
  (∀ i, (F i).x = T.span t i) ∧
  ∀ i₂ i₁ d c, (b.Hit 2 i₂ (chooseDeck z s _ d c) ∧ b.Hit 1 i₁ (chooseDeck z s _ c d))
      ↔ T.Earlier t d

theorem InPlace.reach (ok : T.InPlace b t F) (P : Waiting I x) (d : Deck s (stamps n p.1)) :
    b.Reach P d ↔ T.Earlier t d := ok.2.2.2 _ _ _ _

theorem initial_position (x : Board s n k (stamps n p.1 ++ ts) A₀)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (F i).x=2^(p.2.base+p.1.length)) :
    T.InPlace (Inside.initial z x) 0 F := by
  refine ⟨rfl,fun w => ?_,fun _ => size _,?_⟩
  · rw [fresh];funext i; simp [widths,profile,baseWidths]
  intro i₂ i₁ d c
  exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ => ⟨⟨(i₂,chooseDeck z s _ d c),rfl⟩,⟨(i₁,chooseDeck z s _ c d),rfl⟩⟩⟩

open ReaderPolicy (choice ideal)
variable {y₀ : Board s n k ((e::es) ++ ts) V}
    (b₀ : Inside z x (e::es) y₀) (l : PackedBranch.Layout s j) (h : Rank j.batch)
    (r : Match (cfg n z) e method) {f₀ : ReaderPolicy.Frame ℕ}

theorem first_tick : b₀.pre.length < (stamps n p.1).length ∧
    (stamps n p.1)[b₀.pre.length]? = some e := by
  have eq := b₀.eq
  exact ⟨by have same := congrArg List.length eq;rw [List.length_append,List.length_cons] at same;omega,
    (congrArg (fun w => w[b₀.pre.length]?) eq).trans
      (by simp)⟩

theorem charge_at (hit : ideal T.reader T.ranks [] t = some f₀)
    (batch : f₀.batch = j.batch) (roots : f₀.roots = l.active.roots.map Fin.val)
    (rank : T.got[t]?.getD [] = (l.active.exchange h).map Fin.val)
    (i : Fin s) :
    choice 0 T.reader T.ranks i.val t = RunClock.bit l.active h i := by
  unfold choice
  rw [hit]
  change _ = _ at rank
  simp only [Option.filter,ReaderPolicy.Frame.reads,batch,roots]
  have rank' : (PackedHistory.execute T.reader T.ranks)[t]?.getD [] =
      (l.active.exchange h).map Fin.val := rank
  simp [PackedLink.val_mem,rank',RunClock.bit]

theorem earlier_succ (hit : ideal T.reader T.ranks [] t = some f₀)
    (batch : f₀.batch = j.batch) (roots : f₀.roots = l.active.roots.map Fin.val)
    (rank : T.got[t]?.getD [] = (l.active.exchange h).map Fin.val)
    (d : Deck s (stamps n p.1)) :
    T.Earlier (t+1) d ↔ T.Earlier t d ∧
      (0 ≠ j.batch.held → ∀ v, classes _ d t (l.position v).val = Split.bits l.active h v) := by
  constructor
  · intro ok
    refine ⟨fun i lt => ok i (by omega),?_⟩
    intro active v
    have he := ok t (Nat.lt_succ_self _) _ hit _ (show f₀.reads 0 (l.position v).val by
      rw [ReaderPolicy.Frame.reads,batch,roots]
      exact ⟨active,active_mem l v⟩)
    rw [rank] at he
    exact (Bool.eq_iff_iff.mpr (he.trans (Iff.of_eq decide_eq_true_eq.symm))).trans (marked l h v)
  · rintro ⟨earlier,here⟩ i lt f hf a ha
    by_cases le : i < t
    · exact earlier i le f hf a ha
    have : i = t := by omega
    subst i
    have : f = f₀ := Option.some.inj (hf.symm.trans hit)
    subst f
    rw [ReaderPolicy.Frame.reads,batch,roots] at ha
    obtain ⟨ne,m⟩ := ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    rw [rank,here ne v,← marked l h v,decide_eq_true_eq]

theorem parameters (r : Match (cfg n z) e method)
    (eq : (stamps n p.1)[t]? = some e) :
    ReaderPolicy.Shared.params (Cut.D u p.1) t = (method.second,method.n) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp eq
  have hr := ReaderPolicy.DyadicBlock.radius (by have := u.hn; omega : 2 ≤ n)
  have key := aligned (p:=p) hr t lt
  rw [Nat.zero_add,eq] at key
  rw [Cut.D,show p.1.reverse = ReaderPolicy.DyadicBlock.bandList p.2.base p.1.length from
    congrArg List.reverse p.2.ordered,key]
  refine Prod.ext r.second.symm ?_
  change (e.1.u-2)+1 = method.n
  rw [r.parameter]
  have := r.stamp.valid.1
  omega

end Ticket
end
end ThinMatmul.LiveChart
