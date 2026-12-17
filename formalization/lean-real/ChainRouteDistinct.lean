import Adaptive
import ChainRouteClose

/-! At a common code the actual rank ticket is recoverable from
its local returned value alone. This also covers different terminal
boards, even if they have different dimensions. -/
namespace ThinMatmul.LiveChart.Ticket
open PackedBranch (Job Dots Shapes)
open ThinMatmul.Dyadic (Pair level)
open LiveCap (Site Stamp)
open LiveCap.Inventory
open Adaptive (cfg)
open Cut
noncomputable section
variable {n d s k k' I I' m m' : ℕ} {V A W A' W' : Dots} {jobs : List Job}
    {F G G' : Shapes s} {u : Site n d s jobs V} {z : Adaptive} {p : Piece u F}
    {ts ts' : List Stamp} {T S : Ticket z p}

theorem of_read (same : T.code = S.code) (eq : T.got = S.got) : T = S := by
  obtain ⟨c,u,v⟩ := T
  obtain ⟨c',u',v'⟩ := S
  obtain ⟨_,e,h,_⟩ := Code.mk.inj same
  change c = c' at e
  subst c'
  have a : u = u' := eq_of_heq h
  subst u'
  have b : v = v' := PackedHistory.execute_injective
    (PackedLink.natural ((cfg n z).policy (ticks p) u)) eq
  subst v'
  rfl

theorem of_fits (same : T.code = S.code) {a b : p.2.SmallWord}
    (t : T.Fits a) (s : S.Fits b) (e : a = b) : T = S := by
  apply of_read same
  have r := T.read t
  rw [same,e,S.read s] at r
  exact Option.some.inj r.symm

theorem of_close (same : T.code = S.code)
    {x : Board s n k (stamps n p.1 ++ ts) A} {y : Board s n k ts W}
    {x' : Board s n k' (stamps n p.1 ++ ts') A'} {y' : Board s n k' ts' W'}
    {h : Sweep z x (stamps n p.1) T.reader T.ranks y}
    {h' : Sweep z x' (stamps n p.1) S.reader S.ranks y'}
    {e : Exposed z x (stamps n p.1) T.reader T.ranks y}
    {e' : Exposed z x' (stamps n p.1) S.reader S.ranks y'}
    {f : ∀ i, (x i).w = baseWidths n s}
    {f' : ∀ i, (x' i).w = baseWidths n s}
    {g : ∀ i, (G i).x = 2^p.2.base}
    {g' : ∀ i, (G' i).x = 2^p.2.base}
    {a : First I W G} {b : First I' W' G'}
    (eq : (T.closeWindow I m x y h e f g a).2 = (S.closeWindow I' m' x' y' h' e' f' g' b).2) :
    T = S := by
  apply of_read same
  have r := T.read_closeWindow I m x y h e f g a
  rw [same,eq,S.read_closeWindow] at r
  exact Option.some.inj r.symm

variable (T : Ticket z p) (I m : ℕ)
    (x : Board s n k (stamps n p.1 ++ ts) A) (y : Board s n k ts W)
    (sweep : Sweep z x (stamps n p.1) T.reader T.ranks y)
    (e : Exposed z x (stamps n p.1) T.reader T.ranks y)
    (fresh : ∀ i, (x i).w = baseWidths n s)
    (size : ∀ i, (G i).x = 2^p.2.base)

theorem grade_closeWindow (a : First I W G) :
    ReaderPolicy.Residues.grade ℝ (D u p.1) p.2.ps (T.closeWindow I m x y sweep e fresh size a).2 =
      BlockVariance.center ℝ (bundle (D u p.1) p.2.ps) (grid p (e.back I G a).2.1) := by
  rw [← center_box,T.word_closeWindow]

theorem observe_closeWindow (a : First I W G) :
    let q := (p.2.parts m).get (T.closeWindow I m x y sweep e fresh size a).2
    let R := p.2.make m q.1 T.code
    R.Observes T.ranks ((cfg n z).order p.2.base p.1.length T.state T.ranks)
      a.val.2.2.2
      (fun b j => if b then ((y 2).addr.symm a.val.2.1).2.2 j
        else ((y 1).addr.symm a.val.2.2.1).2.2 j) q.2 := by
  have r := (p.2.target_spec T.code m (T.enclosing I x y sweep e fresh size a).2).2
  have eq : (fun b j => ((T.enclosing I x y sweep e fresh size a).2.shared b j).val) =
      (fun b j => if b then (((y 2).addr.symm a.val.2.1).2.2 j).val
        else (((y 1).addr.symm a.val.2.2.1).2.2 j).val) := by
    funext b j; cases b <;> rfl
  rw [eq] at r
  exact r

end
end ThinMatmul.LiveChart.Ticket
