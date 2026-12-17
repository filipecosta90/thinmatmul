import StartIndex
import ColumnXBundle

/-! Enumerating the copies and input and output wires of a short transform. -/
namespace ThinMatmul.IntegralAlgebra.ColumnX
open Initial (radius reserve width)
open SpareCopies
open Population (ell)
open SingleRun.Spare (reserved)
open IntegralLayers (exponent raw)
open Layer (Layout Support)
open WindowPower (budget)
open PackedFourier.X (stripe)
open Initial.Replay

set_option maxRecDepth 6000
set_option maxHeartbeats 900000
set_option cleanup.letToHave false
section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D N b k : ℕ} {hm : 0 < m} {B S T : Type}

variable (l : List (Axis hm)) (a : Decisions l) (hn : 513 ≤ n) (hu : D ≤ n^5)
    (q : Good n l) (fit : l.length ≤ D*ell n^2)
    (e : B ≃ Fin b) (src dst : Address l B n D ↪ Fin N)
    (enough : b * padded n D * volume l ≤ N)


def serial [DecidableEq S] (s : Schedule S) (nd : s.entries.Nodup) : S ≃ Fin s.size where
  toFun i := ⟨_,List.idxOf_lt_length_of_mem (s.covers i)⟩
  invFun := s.entries.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf nd i)

def ordered (a : Decisions l) (q : Good n l) : coords l ≃ Fin (volume l) :=
  letI := a.coordEq
  (serial (rows l) (row_nd l q)).trans (finCongr (row_count l))

def addressesOf (a : Decisions l) (q : Good n l) (e : B ≃ Fin b) (D : ℕ) :
    Address l B n D ≃ Fin (b*(reserved n D*volume l)) :=
  (e.prodCongr (((Equiv.refl _).prodCongr (ordered l a q)).trans finProdFinEquiv)).trans finProdFinEquiv

def getInput (a : Decisions l) (hn : 513 ≤ n) (q : Good n l) (fit : l.length ≤ D*ell n^2)
    (e : B ≃ Fin b) (src : Address l B n D ↪ Fin N) (y : Slot l n D b) :=
  letI := addressEq (radius n) (SpareCopies.digits l)
  letI := a.coordEq
  (Initial.unpad (radius n) l y.2.2).bind fun z =>
    (locate (addressesOf l a q e D) (encode l hn fit e)
      (y.1,y.2.1,SpareCopies.unpack (radius n) l z)).map src

theorem getInput_eq : getInput l a hn q fit e src = input l hn fit e src := by
  funext y
  let _ := addressEq (radius n) (SpareCopies.digits l)
  let _ := a.coordEq
  simp only [getInput,input,locate_eq _ _ (encode_inj l hn fit e)]

def getOutput (a : Decisions l) (hn : 513 ≤ n) (q : Good n l) (fit : l.length ≤ D*ell n^2)
    (e : B ≃ Fin b) (dst : Address l B n D ↪ Fin N) (i : Fin N) :=
  (locate (addressesOf l a q e D) dst i).map (port l hn fit e)

theorem getOutput_eq : getOutput l a hn q fit e dst = output l hn fit e dst := by
  funext i
  simp only [getOutput,output,locate_eq _ _ dst.injective]

def layoutOf (a : Decisions l) (hn : 513 ≤ n) (fit : l.length ≤ D*ell n^2)
    (enough : b*padded n D*volume l ≤ N) : Layout (Slot l n D b) (Fin N) :=
  letI := a.cellsEq (radius n+1)
  Layout.ofSchedule (slots l n D b) ((slots_size l hn fit b).trans enough)

theorem layoutOf_eq : layoutOf l a hn fit enough = placement l hn fit enough := by
  unfold layoutOf placement
  congr 1
  exact Subsingleton.elim _ _

end
end ThinMatmul.IntegralAlgebra.ColumnX
