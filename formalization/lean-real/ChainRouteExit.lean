import Adaptive
import ChainRoutePathAt
import LiveShell

/-! For a whole ticket, the ranks consumed by the board are exactly
the ranks used by the window model, in the same order. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open ReaderPolicy.Shared ReaderPolicy.DyadicBlock
open Adaptive (cfg)
open Cut
noncomputable section
variable {n d s k : ℕ} {V A W : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    {ts : List Stamp} (T : Ticket z p)

theorem stamps_eq (p : Piece u F) :
    (stamps n p.1).map glyph = Dual.perRoot (level n) (bandList p.2.base p.1.length) := by
  have bands : p.1.reverse = bandList p.2.base p.1.length := congrArg List.reverse p.2.ordered
  rw [ordered_digits u,Cut.D,Dual.chronological,bands]

theorem stamps_length :
    (stamps n p.1).length = ((cfg n z).batches (ticks p) T.c).length := by
  rw [← List.length_map (f:=glyph),stamps_eq]
  exact ((cfg n z).ticks_exact p.2.base p.1.length).symm

private theorem length_ranks {bs : List PackedHistory.Batch} (v : PackedHistory.History bs) :
    (ReaderPolicy.Shared.ranks v).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨h,v⟩ := v
    exact congrArg Nat.succ (ih v)

theorem aligned (hr : 2^level n ≤ n) (j : ℕ) (lt : j < (stamps n p.1).length) :
    params (Dual.alphabet (level n) (bandList p.2.base p.1.length) hr) (0+j) =
      ((glyph (stamps n p.1)[j]).second,(glyph (stamps n p.1)[j]).n) := by
  have hl : j < (Dual.perRoot (level n) (bandList p.2.base p.1.length)).length := by
    rw [← stamps_eq,List.length_map]
    exact lt
  have e : (Dual.perRoot (level n) (bandList p.2.base p.1.length))[j] =
      glyph (stamps n p.1)[j] := by
    have e := congrArg (fun l => (l : List BlockVariance.Move)[j]?) (stamps_eq p)
    simpa only [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hl,Option.map_some,Option.some.injEq] using e.symm
  rw [Nat.zero_add,params,dite_eq_left hl,← e]
  rfl

variable (x : Board s n k (stamps n p.1 ++ ts) A) (y : Board s n k ts W)
    (sweep : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s)

include fresh sweep in
theorem exit_width (b : Bool) :
    (y (if b then 2 else 1)).w = p.2.returned T.code T.ranks b := by
  have hr : 2^level n ≤ n := radius (by have := u.hn;omega)
  have len : (ReaderPolicy.Shared.ranks T.ranks).length = ReaderPolicy.DyadicBlock.ticks (level n)
      (bandList p.2.base p.1.length) :=
    (length_ranks T.ranks).trans ((cfg n z).ticks_exact p.2.base p.1.length)
  have full := List.take_of_length_le (l:=ReaderPolicy.Shared.ranks T.ranks) (Nat.le_of_eq len)
  rw [sweep.follow_eq _ 0 (aligned hr) b,fresh]
  change _ = profile n s T.reader (params (Dual.alphabet _ _ hr)) T.ranks
    (ReaderPolicy.DyadicBlock.ticks (level n) (bandList p.2.base p.1.length)) b
  unfold profile
  rw [full]

end
end ThinMatmul.LiveChart.Ticket
