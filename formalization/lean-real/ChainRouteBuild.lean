import Adaptive
import ChainRouteInject

/-! Assemble the physical point for an arbitrary prefix. Its residue
is the inverse image of the current monomial residue. -/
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

open WindowShear (coordLabels)
open ReaderResidue (label stride stride_pos)
variable {t : ℕ} {d₀ : Deck s (stamps n p.1)} {M : Fin s → ℕ} {U : Bool → Fin s → ℕ}

theorem past_labels (w : Word (readers (p:=p) m r))
    (ok : T.Earlier t d₀) (eq : (clock _).bits w = classes _ d₀)
    {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r)) :
    (T.readerSetup m r).earlier i T.ranks t (i.label w) := by
  intro j lt f hit read
  rw [← (clock _).bit,eq]
  exact ok j.val lt f hit i.index read

theorem seed_key (t : ℕ) (M : Fin s → ℕ) :
    ∃ r : Residues.Keys p.2.ps, (Residues.shapes p.2.ps r).map (fun a => a.t.val) =
      List.ofFn (fun j => (T.seedAt t M j).val) := by
  obtain ⟨r,e⟩ := entry_keys p.2.base p.1.length (by have := u.hn;omega : 4 ≤ n)
    (radius (by have := u.hn;omega : 2 ≤ n)) p.2.short
    (List.replicate s ⟨0,stride_pos (level n) _⟩) (List.ofFn (T.seedAt t M)) (by simp)
  refine ⟨r,Eq.trans (congrArg (List.map (fun a => a.t.val)) e) ?_⟩
  rw [entries,List.map_map,List.map_ofFn]
  rfl

theorem prepare (le : t ≤ (stamps n p.1).length) (ok : T.Allowed t d₀ M U)
    (keys : (Residues.shapes p.2.ps r).map (fun a => a.t.val) =
      List.ofFn (fun j => (T.seedAt t M j).val))
    (w : Word (readers (p:=p) m r)) (eq : (clock _).bits w = classes _ d₀)
    {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r)) (j : Fin s)
    (pos : i.index = j.val) :
    let S := T.readerSetup m r
    let B := S.station i (S.canonical T.ranks) t (i.label w)
    ∃ x : B.now.Point, x.2.2.val.val = M j ∧
      ∀ b, Shape.coord x b = U (front 0 i.index T.reader T.ranks t != b) j := by
  intro S B
  let Q := S.canonical T.ranks
  have time := le.trans (Nat.le_of_eq (clock_size m r i).symm)
  have past := T.past_labels m r w ok.1 eq i
  have same : B.now = S.current i Q t :=
    (S.station_now i Q t _ time).trans (S.earlier_current i Q T.ranks t (T.checked m r).1 _ past time)
  have mono : label (S.current i Q t).positive (M j) = (S.current i Q t).t := by
    apply (T.entry_residue m r i j pos t time M).mpr
    obtain ⟨h,e⟩ := entry_digit m r i Q j pos
    have bound : j.val < (Residues.shapes p.2.ps r |>.map (fun a => a.t.val)).length := by
      rw [List.length_map];exact h
    have eq := congrArg (fun l : List ℕ => l[j.val]?) keys
    rw [List.getElem?_eq_getElem bound,List.getElem_map,List.getElem?_eq_getElem
      (by rw [List.length_ofFn]; exact j.isLt),List.getElem_ofFn] at eq
    rw [e]
    exact (Option.some.inj eq).symm
  rw [same]
  let first := front 0 i.index T.reader T.ranks t
  obtain ⟨x,m,u⟩ := Shape.realize (S.current i Q t) ⟨M j,ok.2.1 j⟩
    (T.length_at m r i j pos t time) mono first (w:=fun b => T.widths t b j)
    (fun b => ((T.checked m r).2 i).2 t time b j pos) (fun b => ⟨U b j,ok.2.2 b j⟩)
  refine ⟨x,m,fun b => ?_⟩
  have h := u (first != b)
  rw [show (first != (first != b)) = b by cases first <;> cases b <;> rfl] at h
  exact h

theorem at_exists (le : t ≤ (stamps n p.1).length) (ok : T.Allowed t d₀ M U) :
    ∃ x, T.At m t d₀ M U x := by
  obtain ⟨r,keys⟩ := T.seed_key t M
  let l := readers (p:=p) m r
  let S := T.readerSetup m r
  let Q := S.canonical T.ranks
  obtain ⟨w,hw,showWord⟩ := prescribe (E m) p.1.reverse (by have := u.hn;omega : 2 ≤ n)
    (radius (by have := u.hn;omega)) p.2.ps r (grid p d₀)
  have eq : (clock l).bits w = classes _ d₀ :=
    hw.trans (funext fun i => funext fun j => grid_flag p d₀ i j)
  let b : Charts w := fun i => S.station i Q t (i.label w)
  let root : ∀ {a}, Cursor a l → Fin s := fun i =>
    ⟨i.index,by rw [←root_count m r];exact i.list_location.choose⟩
  let point : ∀ {a}, (i : Cursor a l) → (b i).now.Point :=
    fun i => (T.prepare m r le ok keys w eq i (root i) rfl).choose
  let f := Charts.assemble w b point
  refine ⟨(p.2.parts m).put r (Charts.land w b f),from_key.mpr
    ⟨showWord _ (Charts.labels w b f),?_⟩⟩
  intro a i j pos
  have h : root i = j := Fin.ext pos
  subst j
  rw [Charts.read_land,Charts.get_assemble]
  exact ⟨T.past_labels m r w ok.1 eq i,point i,rfl,(T.prepare m r le ok keys w eq i (root i) rfl).choose_spec⟩

end
end ThinMatmul.LiveChart.Ticket
