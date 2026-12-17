import Adaptive
import ChainRouteLengths

/-! Recover the exact key from a monomial at any time by undoing
the residue reversals along that root's prefix. -/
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

open ReaderResidue (label stride stride_pos)
abbrev pitchKey (p : Piece u F) := stride (level n) p.2.base

def seedAt (t : ℕ) (M : Fin s → ℕ) (j : Fin s) : Fin (pitchKey p) :=
  (twists (pitchKey p) (choice 0 T.reader T.ranks j.val) t).undo
    (label (stride_pos _ _) (M j))

theorem entry_digit {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (q : Word (readers (p:=p) m r)) (j : Fin s) (pos : i.index = j.val) :
    ∃ h : j.val < (Residues.shapes p.2.ps r).length,
      a.shape (i.label q) = (Residues.shapes p.2.ps r)[j.val]'h := by
  obtain ⟨h,eq⟩ := i.list_location
  simp only [readers,Dual.make,List.getElem_map] at eq
  have aux {x : Shape n} {a : Reader (E m) n}
      (e : Dual.reader (E m) (level n) p.1.reverse (by have := u.hn;omega : 2 ≤ n)
        (radius (by have := u.hn;omega)) x = a) (b : a.D.Labels) :
      a.shape b = x := by subst a; rfl
  have lt : j.val < (Residues.shapes p.2.ps r).length := by
    rw [Residues.count,p.2.length];exact j.isLt
  exact ⟨lt,(aux eq _).trans (congrArg (Residues.shapes p.2.ps r).get (Fin.ext pos))⟩

variable {t : ℕ} {x : Space (readers (p:=p) m r)}
    {M M' : Fin s → ℕ} {U U' : Bool → Fin s → ℕ}

theorem entry_residue {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r))
    (j : Fin s) (pos : i.index = j.val) (t : ℕ) (le : t ≤ a.m) (M : Fin s → ℕ) :
    let S := T.readerSetup m r
    let Q := S.canonical T.ranks
    let y := S.current i Q t
    (label y.positive (M j) = y.t ↔ (T.seedAt t M j).val = (a.shape (i.label Q)).t.val) := by
  intro S Q y
  have start := (start_size m r i Q).1
  let b : Fin (pitchKey p) := Fin.cast start (a.shape (i.label Q)).t
  have valid := (T.checked m r).1
  obtain ⟨h₁,h₂⟩ := S.residue i Q T.ranks rfl valid ((T.checked m r).2 i).1
    b start rfl t le
  let g := twists (pitchKey p) (choice 0 T.reader T.ranks j.val) t
  have endpt : y.t.val = (g.run b).val := by
    rw [pos] at h₂
    exact h₂
  have digit : (label y.positive (M j)).val = (label (stride_pos (level n) p.2.base) (M j)).val :=
    congrArg (fun d => M j % d) h₁
  rw [← Fin.val_inj,digit,endpt,Fin.val_inj]
  change _ ↔ (g.undo _).val = b.val
  rw [Fin.val_inj]
  constructor
  · intro h; rw [h,g.left]
  · intro h; rw [← h,g.right]

theorem residue_data (le : t ≤ (stamps n p.1).length)
    (h : (T.readerSetup m r).Image ((T.readerSetup m r).canonical T.ranks) T.ranks t x M U) :
    (Residues.shapes p.2.ps r).map (fun a => a.t.val) = List.ofFn (fun j => (T.seedAt t M j).val) := by
  apply List.ext_getElem
  · rw [List.length_map,Residues.count,p.2.length,List.length_ofFn]
  intro j h₁ h₂
  rw [List.getElem_map,List.getElem_ofFn]
  let b : Fin s := ⟨j,by simpa only [List.length_ofFn] using h₂⟩
  let i := occurrence (l:=readers (p:=p) m r) (root_count m r) b
  have pos : i.index = b.val := Cursor.index_fromFin _ _
  let S := T.readerSetup m r
  let Q := S.canonical T.ranks
  have time := le.trans (Nat.le_of_eq (clock_size m r i).symm)
  obtain ⟨past,full⟩ := h i b pos
  obtain ⟨u,_,em,_⟩ := full
  have mono := u.2.2.property
  rw [em] at mono
  have e : (S.station i Q t (i.read x).1).now = S.current i Q t :=
    (S.station_now i Q t _ time).trans (S.earlier_current i Q T.ranks t (T.checked m r).1 _ past time)
  change label (S.station i Q t (i.read x).1).now.positive (M b) =
    (S.station i Q t (i.read x).1).now.t at mono
  rw [e] at mono
  obtain ⟨lt,digit⟩ := entry_digit m r i Q b pos
  have code := (T.entry_residue m r i b pos t time M).mp mono
  rw [digit] at code
  exact code.symm

theorem keys_ext {ps : List (Shape n)} {u v : Residues.Keys ps}
    (e : (Residues.shapes ps u).map (fun a => a.t.val) =
      (Residues.shapes ps v).map (fun a => a.t.val)) : u = v := by
  induction ps with
  | nil => cases u; cases v; rfl
  | cons p ps ih =>
    exact Prod.ext (Fin.ext (List.cons.inj e).1) (ih (List.cons.inj e).2)

end
end ThinMatmul.LiveChart.Ticket
