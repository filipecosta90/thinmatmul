import Adaptive
import ChainRouteGuard

/-! The actual pair, shift and digit parameters of an arbitrary
prefix of the flattened clock. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp steps)
open LiveCap.Inventory
open Adaptive (cfg)
open ReaderPolicy ReaderPolicy.DyadicBlock ReaderPolicy.Shared
open ReaderResidue (Shape)
open BlockVariance BlockVariance.Reader
open IntegralAlgebra (E)
open Cut
noncomputable section
variable {n d s m : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    (T : Ticket z p) (m : ℕ) (r : Residues.Keys p.2.ps)

theorem root_count : (readers (p:=p) m r).length = s :=
  (Dual.make_size ..).trans ((Residues.count _ r).trans p.2.length)

variable {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
include i
theorem clock_size : a.m = (stamps n p.1).length := by
  refine (Dual.make_ticks (E m) _ _ _ _ _ i).trans ?_
  rw [← List.length_map (f:=glyph),ordered_digits u,Cut.D,Dual.chronological]
  rfl

theorem clock_params : params a.D = params (D u p.1) := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (occurs (E m) i)
  rfl

theorem clock_digits (k : Fin a.m) (h : k.val < (stamps n p.1).length) :
    (a.D.second k,a.D.n k) =
      ((stamps n p.1)[k.val].2.1, (glyph (stamps n p.1)[k.val]).n) := by
  refine (params_at _ _).symm.trans ?_
  rw [clock_params m r i,Cut.D,show p.1.reverse = bandList p.2.base p.1.length from
    congrArg List.reverse p.2.ordered]
  have h0 := aligned (p:=p) (radius (by have := u.hn;omega : 2 ≤ n)) k.val h
  rw [Nat.zero_add] at h0
  exact h0

omit i
private theorem pairs_at (ps : List Pair) (t : ℕ) (h : t < (ps.flatMap steps).length) :
    ps[t/4]? = some ((ps.flatMap steps)[t]).1 := by
  induction ps generalizing t with
  | nil => contradiction
  | cons a ps ih =>
    by_cases early : t < 4
    · interval_cases t <;> rfl
    have h' : 4 ≤ t := Nat.le_of_not_gt early
    have n : t-4 < (ps.flatMap steps).length := by
      simp only [List.flatMap_cons,List.length_append,steps,List.length_cons,List.length_nil] at h
      omega
    rw [show t/4 = (t-4)/4+1 by omega,List.getElem?_cons_succ,ih _ n]
    congr 2
    simp only [List.flatMap_cons,List.getElem_append_right (show (steps a).length ≤ t from h')]
    rfl

theorem clock_order (p : Piece u F) :
    stamps n p.1 = (LiveChart.ticks p).flatMap steps := by
  unfold stamps ZeroTilt.pairs LiveChart.ticks itinerary
  rw [show p.1.reverse = bandList p.2.base p.1.length from congrArg List.reverse p.2.ordered]
  rfl

theorem clock_shift {t : ℕ} (h : t < (stamps n p.1).length)
    (f : Frame ℕ) (hit : ideal T.reader T.ranks [] t = some f) (j : ℕ) :
    (T.readerSetup m r).shift f j = (stamps n p.1)[t].1.h := by
  change RunClock.shift (LiveChart.ticks p) f j = _
  rw [RunClock.shift,RunClock.prefix_length _ _ _ _ _ hit,List.length_nil,Nat.zero_add]
  have hx : (LiveChart.ticks p)[t/4]? = some (stamps n p.1)[t].1 := by
    have aux (es : List Stamp) (eq : es = (LiveChart.ticks p).flatMap steps) (hl : t < es.length) :
        (LiveChart.ticks p)[t/4]? = some es[t].1 := by subst es; exact pairs_at _ _ hl
    exact aux _ (clock_order p) h
  rw [hx]
  rfl

end
end ThinMatmul.LiveChart.Ticket
