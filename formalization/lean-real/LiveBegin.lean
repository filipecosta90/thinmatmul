import LiveReplay
import Adaptive
import LiveFront
import LiveHeights

/-! Install the first physical front on the actual retained rectangle.
It uses the original policy, exact address numbering and target dots. -/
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
variable {o : Cut.Order u F₀} {q₀ : Plan s jobs₀ F₀ G}
    {es ts : List Stamp}

def changeList (eq : ts = es) (x : Board s n k es V) : Board s n k ts V :=
  eq.symm ▸ x

theorem changeList_fresh (eq : ts = es) (x : Board s n k es V)
    (fresh : ∀ i, (x i).w = baseWidths n s) :
    ∀ i, (changeList eq x i).w = baseWidths n s := by
  subst ts;exact fresh

theorem changeList_selected (eq : ts = es) (x : Board s n k es V)
    (z : Adaptive) {I : ℕ} (y : First I V F) :
    selected z (changeList eq x) y =
      Equiv.cast (congrArg (Deck s) eq.symm) (selected z x y) := by
  subst ts;rfl

theorem changeList_live (eq : ts = es) (x : Board s n k es V)
    {rs ws} (mapped : Mapped (cfg n z) rs ws x f) :
    Mapped (cfg n z) rs ws (changeList eq x) f := by
  subst ts; exact mapped

theorem card_windows (o : Cut.Order u F₀) :
    LiveCap.Inventory.windows n u.chunk = o.seq.reverse.length - 1 + 1 := by
  rw [← LiveCap.Inventory.sheets_length,sheet_order o,List.length_map]
  have := seq_positive o
  omega

theorem first_sheet (o : Cut.Order u F₀) :
    LiveCap.Inventory.sheets n u.chunk =
      ((pages o.seq.reverse).headD []) :: (pages o.seq.reverse).tail := by
  rw [sheet_order o]
  change pages _ = _
  have h : 0 < (pages o.seq.reverse).length := by rw [pages,List.length_map];exact seq_positive o
  generalize pages o.seq.reverse = qs at h ⊢
  cases qs with
  | nil => contradiction
  | cons => rfl

variable (hm : 0 < m) (mark : LiveCap.Marked (cfg n z) u.chunk q₀)
    (B : Book z o) (auth : Auth z o B q₀) {hi : ℕ}
    (size : ∀ i, (F₀ i).x = 2^hi)

def begin : Front hm z (returned jobs₀ (n^50) A) G o.seq.reverse B.c hi where
  state := B.state
  dots := u.kept
  jobs := jobs₀
  src := F₀
  plan := q₀
  flow := (LiveCap.Inventory.replay hm u mark (card_windows o) (first_sheet o)).choose
  row := changeList (list_flat o) (LiveCap.Inventory.start u (card_windows o))
  size := size
  fresh _ := changeList_fresh _ _ (fun _ => rfl)
  live := changeList_live _ _
    (LiveCap.Inventory.replay hm u mark (card_windows o) (first_sheet o)).choose_spec.2.1
  policy := auth

theorem begin_ready : Routed.Ready n (begin hm mark B auth size).flow :=
  (LiveCap.Inventory.replay hm u mark (card_windows o) (first_sheet o)).choose_spec.1

theorem begin_chosen {x : PackedBranch.Pools} (pos : 0 < n^50)
    (ok : PackedBranch.Pooled jobs₀ (n^50) A x) :
    LiveCap.Inventory.select hm u.hn z q₀ pos ok =
      some ⟨u.kept,u.fits,(begin hm mark B auth size).flow⟩ :=
  (LiveCap.Inventory.replay hm u mark (card_windows o) (first_sheet o)).choose_spec.2.2 pos ok

theorem begin_selected {I : ℕ} (y : First I u.kept F₀) :
    selected z (begin hm mark B auth size).row y =
      Equiv.cast (congrArg (Deck s) (list_flat o).symm) (chosen u z y) := by
  change selected z (changeList (list_flat o) (LiveCap.Inventory.start u (card_windows o))) y = _
  rw [changeList_selected,selected_start]

end Front

end
end ThinMatmul.LiveChart
