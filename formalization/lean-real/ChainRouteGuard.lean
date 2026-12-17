import Adaptive
import ChainRouteAt

/-! Clock guarantees for every residue key of the physical cut.
The canonical history is fixed independently of the local word. -/
namespace ThinMatmul
namespace RunClock.Config
open BlockVariance BlockVariance.Reader ReaderPolicy ReaderPolicy.Shared
open ReaderPolicy.DyadicBlock ReaderResidue
open PackedHistory (History execute numbers)
open LiveCap.Inventory (profile)
noncomputable section
variable {s b : Nat} {c : Counts} (a : Config)
    (K : Type) [Lean.Grind.CommRing K] (b₀ r : Nat) (hn : 4 ≤ a.n) (hr : 2^b ≤ a.n)
    (w : State s c) (short : r ≤ Population.ell a.n)
    (v : History (a.batches (itinerary b b₀ r) c))

include short in
theorem equipped (ds : List Nat) (ps : List (Shape a.n))
    (bands : ds = bandList b₀ r) (size : ps.length = s)
    (entry : ∀ z ∈ ps, Entry b b₀ r z) (large : ∀ z ∈ ps, a.n^92 ≤ least z) :
    let l := Dual.make K b ds (by omega : 2 ≤ a.n) hr ps
    let S := a.plugged K b₀ r hn hr w (decode 4 (numbers 4 PackedHistory.empty v 0)) ds ps
    let Q := S.canonical v
    S.Valid Q v ∧ ∀ {x : Reader K a.n} (i : Cursor x l),
      (∀ (k : Fin x.m) (f : Frame ℕ), S.source i k Q = some f → S.Room i k f (S.current i Q k.val)) ∧
      ∀ t ≤ x.m, ∀ z, ∀ j : Fin s, i.index = j.val →
        ((S.current i Q t).orient (front 0 i.index S.policy v t != z)).v =
          profile a.n s S.policy (params (Dual.alphabet b ds hr)) v t z j := by
  subst ds
  let held := decode 4 (numbers 4 PackedHistory.empty v 0)
  let S := a.routed K b₀ r hn hr ps w held
  have ok : S.Valid (S.canonical v) v :=
    S.valid_encoded (by decide : 4 ≤ 4) PackedHistory.empty _ rfl
      (a.covers K b₀ r hn hr ps w size v)
  refine ⟨ok,?_⟩
  intro x i
  refine ⟨(a.routed_guard K b₀ r hn hr ps w held short size entry i).1 _ ,?_⟩
  intro t le z j pos
  exact (a.profile_width K b₀ r hn hr ps w held short size entry large i _ v ok t le z j pos).symm
end
end RunClock.Config

namespace LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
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
    (T : Ticket z p)

abbrev readers (m : ℕ) (r : Residues.Keys p.2.ps) :=
  Dual.make (E m) (level n) p.1.reverse (by have := u.hn; omega : 2 ≤ n)
    (radius (by have := u.hn;omega)) (Residues.shapes p.2.ps r)

abbrev readerSetup (m : ℕ) (r : Residues.Keys p.2.ps) : Setup (readers (p:=p) m r) :=
  p.2.make m r T.code

variable (m : ℕ) (r : Residues.Keys p.2.ps)

theorem entry (y : Shape n) (h : y ∈ Residues.shapes p.2.ps r) :
    DyadicBlock.Entry (level n) p.2.base p.1.length y ∧ n^92 ≤ least y := by
  have raw (xs : List (Shape n)) (v : Residues.Keys xs) (h : y ∈ Residues.shapes xs v) :
      ∃ a ∈ xs, ∃ t, y = Residues.change a t := by
    induction xs with
    | nil => contradiction
    | cons a xs ih =>
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨a,List.mem_cons_self,v.1,rfl⟩
      obtain ⟨b,hb,t,rfl⟩ := ih v.2 h
      exact ⟨b,List.mem_cons_of_mem _ hb,t,rfl⟩
  obtain ⟨a,ha,t,rfl⟩ := raw _ r h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨⟨rfl,rfl,Nat.max_le.mpr ⟨le_rfl,le_rfl⟩⟩,Nat.le_min.mpr ⟨le_rfl,le_rfl⟩⟩

theorem checked :
    let S := T.readerSetup m r
    let Q := S.canonical T.ranks
    S.Valid Q T.ranks ∧ ∀ {x : Reader (E m) n} (i : Cursor x (readers (p:=p) m r)),
      (∀ (k : Fin x.m) (f : Frame ℕ), S.source i k Q = some f → S.Room i k f (S.current i Q k.val)) ∧
      ∀ t ≤ x.m, ∀ z, ∀ j : Fin s, i.index = j.val →
        ((S.current i Q t).orient (front 0 i.index S.policy T.ranks t != z)).v =
          T.widths t z j := by
  have hn : 4 ≤ n := by have := u.hn; omega
  exact (cfg n z).equipped (E m) p.2.base p.1.length hn
    (radius (by omega : 2 ≤ n)) T.state p.2.short T.ranks p.1.reverse _
    (congrArg List.reverse p.2.ordered) ((Residues.count _ _).trans p.2.length)
    (fun y h => (entry r y h).1) (fun y h => (entry r y h).2)

end
end LiveChart.Ticket
end ThinMatmul
