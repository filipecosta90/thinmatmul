import Adaptive
import ChainRouteTiming

/-! At each tick, the local chart loses precisely the physical
stride on a shortening move, independently of the residue. -/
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

variable {a : Reader (E m) n} (i : Cursor a (readers (p:=p) m r)) (j : Fin s)
    (pos : i.index = j.val)
include i
theorem start_size (q : Word (readers (p:=p) m r)) :
    DyadicBlock.Entry (level n) p.2.base p.1.length (a.shape (i.label q)) := by
  obtain ⟨x,xs,eq⟩ := List.mem_map.mp (occurs (E m) i)
  have same {x : Shape n} {a : Reader (E m) n}
      (e : Dual.reader (E m) (level n) p.1.reverse (by have := u.hn;omega : 2 ≤ n)
        (radius (by have := u.hn;omega)) x = a) (b : a.D.Labels) :
      a.shape b = x := by subst a; rfl
  rw [same eq]
  exact (entry r x xs).1

include pos in
theorem length_at (t : ℕ) (le : t ≤ a.m) :
    let S := T.readerSetup m r
    (S.current i (S.canonical T.ranks) t).L = T.span t j := by
  let S := T.readerSetup m r
  let q := S.canonical T.ranks
  have ok := (T.checked m r).1
  change (S.current i q t).L = _
  induction t with
  | zero => exact (start_size m r i q).2.1
  | succ t ih =>
    let k : Fin a.m := ⟨t,le⟩
    have bound : k.val < (stamps n p.1).length := (clock_size m r i) ▸ k.isLt
    have orig : (S.current i q k.val).L = T.span k.val j := ih (by omega)
    change (S.current i q (k.val+1)).L = T.span (k.val+1) j
    have use : choice 0 T.reader T.ranks j.val k.val =
        (S.source i k q).map (fun _ => (i.label q k).1) := by
      rw [← pos]
      exact S.scheduled i q T.ranks ok rfl k
    rw [span,dite_eq_left bound,use,← orig,S.advance]
    cases src : S.source i k q with
    | none =>
      have e : S.pick i k q = none := by rw [Setup.pick,Setup.test,src]; rfl
      rw [e]; simp [debit]
    | some f =>
      have hit : ideal T.reader T.ranks [] k.val = some f :=
        ((S.exact_source i k q T.ranks ok f).mp src).1
      have room : S.Room i k f (S.current i q k.val) := ((T.checked m r).2 i).1 k f src
      rw [S.live i k q f src room]
      change ReaderResidue.childLength (a.D.second k) (i.label q k).1 (a.D.n k) *
        S.shift f i.index = (S.current i q k.val).L - debit _ (some (i.label q k).1)
      have shift : S.shift f i.index = (stamps n p.1)[k.val].1.h :=
        T.clock_shift m r bound f hit _
      generalize (i.label q k).1 = bit
      rw [room.2.2.2.1,shift,(Prod.mk.inj (clock_digits m r i k bound)).1]
      cases bit <;> cases c : (stamps n p.1)[k.val].2.1 <;>
        simp [debit,ReaderResidue.childLength,ReaderSwap.a1,c,Nat.succ_mul]

end
end ThinMatmul.LiveChart.Ticket
