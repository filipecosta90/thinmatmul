import PrintProgram
import WindowInterface

/-! Enumerate spectator coordinates directly and issue the matrix ribbon. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within)
open PackedHistory (Batch)
open PackedFourier (Ticket)
open PackedBranch (Shapes)
open SingleRun (Three columns radix)
open SingleRun.Spare (reserved)
open SmoothOrders (Reserved needed lengthAt paddedAt commonBits)
open IntegralAlgebra.ColumnX (grid padded GridAddr)
open IntegralAlgebra.BodyColumns (Grid)
section
set_option maxRecDepth 4900
set_option maxHeartbeats 800000
variable {m n D u h Q N H M p : ℕ} {hm : 0 < m}
  {S X J : Type} {xs : List X} {js : List J} {s : Schedule S}
  {a : Three n D M} {ts : List Ticket} {F G : Shapes (2*D)} {w : needed n a.lists → ℕ}
  (b₀ : Prepared n D M a ts F G)
  (res : Reserved n H (lengthAt n a.lists) p m w)
  {l : List Batch} (hl : l ∈ a.lists)


def enumerateList [DecidableEq X] (xs : List X) (nd : xs.Nodup) :
    {x // x ∈ xs} ≃ Fin xs.length where
  toFun x := ⟨_,List.idxOf_lt_length_of_mem x.property⟩
  invFun i := ⟨xs.get i,List.get_mem _ i⟩
  left_inv _ := Subtype.ext (List.idxOf_get _)
  right_inv i := Fin.ext (List.get_idxOf nd i)

def enumerateBundle [DecidableEq X] [DecidableEq J] (u : ℕ) (nd : xs.Nodup) (nj : js.Nodup) :
    bundle u xs js ≃ Fin (u * (xs.length * js.length)) :=
  ((Equiv.refl _).prodCongr (((enumerateList xs nd).prodCongr (enumerateList js nj)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def matrix_ribbon [DecidableEq X] [DecidableEq J] [DecidableEq S] (small : m ≤ 2^commonBits n)
    (dst : BlockAddr (h*u) xs js (grid n l) (columns (radix n) l) ↪ S)
    (hr : h = reserved n D) (dx : xs.Nodup) (dj : js.Nodup)
    (enough : padded n D * u * (xs.length * (js.length *
      (wires (grid n l) (columns (radix n) l)).length)) ≤ s.size) (nd : s.entries.Nodup) :
    ColumnRibbon n D 7 (Initial.width n) (n^29) s true (columnCost n D (paddedAt w) l) dst
      ((BodyColumns.actual b₀ res hl small).left (BodyColumns.room res hl)
        (padded_group res l hl).cap) := by
  subst h
  have fit : u * (xs.length * js.length) * padded n D *
      (wires (grid n l) (columns (radix n) l)).length ≤ s.size := by
    convert enough using 1
    ring
  let a := ColumnX.printProgram b₀ res hl small (enumerateBundle u dx dj)
    (bundled dst) (bundled dst) fit nd
  refine ⟨a.val,?_⟩
  obtain ⟨g,ok⟩ := a.property
  refine ⟨⟨g.depth.trans (Nat.le_add_right ..),g.power.trans (Nat.le_add_right ..),g.bits,?_⟩,?_⟩
  · intro h
    obtain ⟨z,hz,rb,bz⟩ := g.grade h
    exact ⟨z,hz,rb,bz.trans (Nat.le_add_right ..)⟩
  intro v i x j data hdata
  obtain ⟨⟨k,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ok v (t,x,j) k data hdata


end
end ThinMatmul.ChainRows
