import Adaptive
import LiveDebit
import ChainRoutePathAt

/-! Shrinkage along any prefix, with the actual intermediate layouts
and the reader's ranks. The policy past has no effect on the bit of
the active split once the current state is fixed. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable  {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}
open ReaderPolicy (TwoMoves choice ideal)
open PackedHistory (History Policy Batch execute Active)
open ClockPlan (parentAt childAt face)
open MultiState (Shape)

variable {U : Dots} {rs ts : List Stamp} {jobs' : List Job} {F' : Shapes s}
    {x : Board s n k es V} {y : Board s n k ts U}
    {q' : Plan s jobs' F' G} {f : Flow (K hm) s W q V} {g : Flow (K hm) s W q' U}
variable {bs : List Batch} {P : Policy ℕ bs} {w : History bs}

private theorem bit_with_past (P : Policy ℕ bs) (w : History bs) (i t : ℕ) (b : Bool)
    (p q : List (List ℕ)) :
    ((ideal P w p t).filter (fun g => decide (g.reads 0 i))).map (fun _ => b) =
    ((ideal P w q t).filter (fun g => decide (g.reads 0 i))).map (fun _ => b) := by
  induction bs generalizing t p q with
  | nil => rfl
  | cons j bs ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨h,w⟩ := w
    cases t with
    | zero =>
      simp only [ideal,Option.filter,ReaderPolicy.Frame.reads]
      split <;> rfl
    | succ t =>
      rw [ideal,ideal]
      exact ih _ _ _ _ _

private theorem skip_policy {B : Batch} (A : Active ℕ B) (P : List ℕ → Policy ℕ bs)
    (h : Rank B) (v : History bs) (i : ℕ) :
    skip (choice (bs:=B::bs) 0 (A,P) (h,v) i) 1 =
      choice 0 (P (A.exchange h)) v i := by
  funext t
  rw [skip,Nat.add_comm,choice,ideal,execute,List.getElem?_cons_succ,choice]
  exact bit_with_past _ _ _ _ _ _ _

private theorem first_policy (l : Layout s j) (P : List ℕ → Policy ℕ bs)
    (h : Rank j.batch) (v : History bs) (i : Fin s) :
    choice (bs:=j.batch::bs) 0 (PackedLink.active l.active,P) (h,v) i.val 0 =
      RunClock.bit l.active h i := by
  simp only [choice,ideal,ReaderPolicy.Frame.reads,execute,List.getElem?_cons_zero,
    Option.getD_some,PackedLink.exchange]
  simp [PackedLink.active,PackedLink.val_mem,RunClock.bit,Option.filter]

theorem Path.shrinkage (h : Path z x f rs P w y g) (i : Fin s) :
    (F i).x = (F' i).x + shrink (choice 0 P w i.val) rs := by
  induction h with
  | nil => rfl
  | cons x l tail r method f h P v path ih =>
    rw [shrink,first_policy,skip_policy,root_change r.stamp l h i,ih]
    omega

end
end ThinMatmul.LiveCap.Inventory
