import Adaptive
import LiveInPlaceStep
import ChainRouteClose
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

private theorem earlier_bound {bs : List Batch} (P : Policy ℕ bs) (v : History bs)
    (past : List (List ℕ)) (f : ReaderPolicy.Frame ℕ) (t : ℕ)
    (eq : ReaderPolicy.ideal P v past t = some f) : t < bs.length := by
  induction bs generalizing t past with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨h,v⟩ := v
    cases t with
    | zero => exact Nat.succ_pos _
    | succ t =>
      rw [ReaderPolicy.ideal] at eq
      exact Nat.succ_lt_succ (ih _ _ _ _ eq)

variable {y' : Board s n k ts V} (b' : Inside z x [] y')
    (ok : T.InPlace b' (stamps n p.1).length F)

def closed : Exposed z x (stamps n p.1) T.reader T.ranks y' where
  pull i :=
    ⟨fun w => b'.pull i (w,()),fun _ _ he => (Prod.mk.inj ((b'.pull i).injective he)).1⟩
  good y₂ y₁ := by
    let d₂ := b'.pull 2 (y₂,())
    let d₁ := b'.pull 1 (y₁,())
    let D := weave z s (stamps n p.1) (d₂.2,d₁.2)
    have past : T.Earlier (stamps n p.1).length D.1 := by
      apply (ok.2.2.2 d₂.1 d₁.1 D.1 D.2).mp
      change b'.Hit 2 d₂.1 ((weave z s _).symm D).1 ∧ b'.Hit 1 d₁.1 ((weave z s _).symm D).2
      rw [show (weave z s _).symm D = _ from (weave z s _).symm_apply_apply _]
      exact ⟨⟨(y₂,()),rfl⟩,⟨(y₁,()),rfl⟩⟩
    apply (ReaderPolicy.branches_iff _ _ _ _ [] 0).mpr
    intro i f hf j read
    have lt : i < (stamps n p.1).length := by
      rw [T.stamps_length]
      exact earlier_bound _ _ _ _ _ hf
    rw [Nat.zero_add]
    exact past i lt f hf j read

theorem closed_back (I : ℕ) (a : First I V F) :
    (T.closed b' ok).back I F a = b'.back I F a := rfl

end Ticket
end
end ThinMatmul.LiveChart
