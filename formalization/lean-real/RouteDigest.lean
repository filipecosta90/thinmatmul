import Adaptive
import ChainRouteAt
import RouteLayer
import LiveInside

namespace ThinMatmul.LiveChart
open LiveCap (Stamp Site)
open LiveCap.Inventory (Deck glyph stamps)
open BlockVariance (Move Tuple Reader)
open BlockVariance.Reader (Space Word Cursor)
open PackedBranch (Job Shapes Dots)
open ReaderPolicy ReaderPolicy.DyadicBlock
open ReaderResidue (Digits Shape)
open IntegralAlgebra (E)
open scoped Classical
noncomputable section
variable {n m s d t : ℕ} {V : Dots} {jobs : List Job} {F : Shapes s}
    {u : Site n d s jobs V} {p : Cut.Piece u F} {z : Adaptive}
    {es rs ts : List Stamp} {e : Stamp}

abbrev Token := Bool × ℕ

def token {s : Bool} {n : ℕ} (x : ReaderSwap.Digit s n) : Token := (x.1,x.2.val)

theorem token_inj {s : Bool} {n : ℕ} : Function.Injective (@token s n) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  obtain ⟨rfl,h⟩ := Prod.mk.inj h
  exact congrArg (Sigma.mk _) (Fin.ext h)

def traceSlot (l : List Move) (x : Tuple l) : List Token :=
  (serial l x).map (fun i => token i.2)

def deckRow (es : List Stamp) (x : Deck s es) (i : Fin s) :=
  traceSlot (es.map glyph) (pack s es x i)

theorem convert_token (D : Digits n m) (k : Fin m) (x : D.Value k) :
    token (D.convert k x) = token x := by
  have shift (s : Bool) (a : ℕ) (e : 0 < a) (i : ReaderSwap.Digit s a) :
      token (n:=a-1+1) (s:=s) ((Nat.sub_add_cancel e).symm ▸ i) = token i := by
    cases a
    · contradiction
    · rfl
  exact shift _ _ (D.pos k) _

theorem rowLabel (D : Digits n m) (x : D.Labels) :
    traceSlot D.moves (labels D x) = List.ofFn (fun i => token (x i)) := by
  induction m with
  | zero => rw [List.ofFn_zero]; rfl
  | succ m ih =>
    rw [List.ofFn_succ]
    change token (D.convert 0 (x 0)) ::
      traceSlot D.tail.moves (labels D.tail (fun i => x i.succ)) = _
    rw [convert_token]
    exact congrArg (List.cons _) (ih D.tail (fun i => x i.succ))

theorem rowBox (K : Type) [Lean.Grind.CommRing K] (b : ℕ) (ls : List ℕ)
    (hn : 2 ≤ n) (hr : 2^b ≤ n) (ps : List (Shape n)) (key : Residues.Keys ps)
    (y : Space (Dual.make K b ls hn hr (Residues.shapes ps key)))
    (f : Fin ps.length → Tuple (Dual.alphabet b ls hr).moves)
    (eq : (box (Dual.alphabet b ls hr) ps ((Residues.split K b ls hn hr ps).put key y)).1 =
      rowsOf (Dual.alphabet b ls hr) ps f)
    {a} (i : Cursor a (Dual.make K b ls hn hr (Residues.shapes ps key)))
    (j : Fin ps.length) (atRoot : i.index = j.val) :
    traceSlot _ (f j) = List.ofFn (fun k => token ((i.read y).1 k)) := by
  let D := Dual.alphabet b ls hr
  induction ps generalizing a with
  | nil => exact Fin.elim0 j
  | cons p ps ih =>
    have parts :
        (labels D y.1.1,(box D ps ((Residues.split K b ls hn hr ps).put key.2 y.2)).1) =
        (f 0,rowsOf D ps (fun i => f i.succ)) := (combine D.moves (bundle D ps)).injective eq
    change Cursor a (_ :: Dual.make K b ls hn hr (Residues.shapes ps key.2)) at i
    cases i with
    | here =>
      have : j = 0 := Fin.ext atRoot.symm
      subst j
      rw [← (Prod.mk.inj parts).1]
      exact rowLabel D _
    | later r i =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.succ_ne_zero _ atRoot)
      | succ j =>
        exact ih key.2 y.2 (fun i => f i.succ) (Prod.mk.inj parts).2 i j (Nat.succ.inj atRoot)


theorem Ticket.At.row {T : Ticket z p} {v : Deck s (stamps n p.1)}
    {M : Fin s → ℕ} {U : Bool → Fin s → ℕ} {y : p.2.Local}
    (spot : T.At m t v M U y) {a}
    (i : Cursor a (Dual.make (E m) (Dyadic.level n) p.1.reverse
      (by have := u.hn; omega : 2 ≤ n)
      (DyadicBlock.radius (by have := u.hn; omega))
      (Residues.shapes p.2.ps ((p.2.parts m).get y).1)))
    (j : Fin s) (atRoot : i.index = j.val) :
    deckRow _ v j =
      List.ofFn (fun k => token ((i.read ((p.2.parts m).get y).2).1 k)) := by
  let a := (p.2.parts m).get y
  let f := (Equiv.arrowCongr (finCongr p.2.length.symm)
    (castOrder (ordered_digits u p.1)).e) (pack s _ v)
  have eq : (box (Cut.D u p.1) p.2.ps ((p.2.parts m).put a.1 a.2)).1 =
      rowsOf (Cut.D u p.1) p.2.ps f := by
    unfold a
    erw [(p.2.parts m).right]
    exact spot.1
  have h := rowBox (E m) (Dyadic.level n) p.1.reverse
    (by have := u.hn; omega : 2 ≤ n) (DyadicBlock.radius (by have := u.hn; omega))
    p.2.ps a.1 a.2 f eq i (Fin.cast p.2.length.symm j) atRoot
  refine Eq.trans ?_ h
  change _ = traceSlot _ ((castOrder (ordered_digits u p.1)).e (pack s _ v j))
  rw [traceSlot,(castOrder _).list]
  rfl


end
end ThinMatmul.LiveChart
