import PlaceWireScan
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 5600
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch History)
open PackedRestriction (Slot Wire Dot Tag tags)
open MultiState (Coord schedule)
open SingleRun (Three radix)
open ColumnX (grid)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n H L μ d p m I U V s : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
  {l : List Batch} (hl : l ∈ t.lists)
open IntegralAlgebra.VectorBranch (On Selected)
variable [DecidableEq (Port n l)]

abbrev targets (n : ℕ) (l : List Batch) (a : Fin 3) (I U V : ℕ) (f : Fin s → ℕ) :
    List (Terminal n l a I U V s) :=
  schedule (I*(PackedHistory.all l).length)
      (U*(PackedRestriction.box (SingleRun.right n l (a+2)) (arity n l)).length)
      (V*(PackedRestriction.box (SingleRun.right n l (a+1)) (arity n l)).length) f

theorem rank_ok (a : Fin 3) {j : Tag l} (hj : j ∈ tags (radix n) l)
    (z : Port n l) (I U V : ℕ) (f : Fin s → ℕ) :
    let zs := targets n l a I U V f
    let r := firstRank (read n l a j z) zs
    r.value = (request b R hl a j z).rank zs ∧
    r.bits ≤ rankFee l.length zs.length (readFee n zs.length.log2) :=
  firstRank_ok (read n l a j z) (request b R hl a j z) (read_ok b R hl a hj z) _
    (fun u hu => read_le b R hl a hj z u (f:=f) hu)

theorem source_ok [DecidableEq (Coord I U V s)] (a : Fin 3) {j : Tag l}
    (hj : j ∈ tags (radix n) l) (z : Port n l) (f : Fin s → ℕ)
    (r : Selected 0 ((request b R hl a j z).rank (targets n l a I U V f)))
    (y : On (schedule I U V f)) :
    let zs := targets n l a I U V f
    let w := findSource (read n l a j z) r.val y.val zs
    w.value = (request b R hl a j z).query zs r y ∧
    w.bits ≤ findFee l.length (height l) s (schedule I U V f).length.log2
      (readFee n zs.length.log2) zs.length :=
  findSource_ok (read n l a j z) (request b R hl a j z) (read_ok b R hl a hj z)
    (fun u hu => read_le b R hl a hj z u (f:=f) hu)
    (fun u hu => small_of_mem (reduced f u hu)) r y (small_of_mem y.property)

def rankGetter (a : Fin 3) (d I U V : ℕ) (f : Fin s → ℕ) :
    let zs := targets n l a I U V f
    Getter (fun k : School n d l => (request b R hl a k.2.1.val k.2.2).rank zs)
      (rankFee l.length zs.length (readFee n zs.length.log2)) :=
  ⟨fun k => firstRank (read n l a k.2.1.val k.2.2) (targets n l a I U V f),
   fun k => (rank_ok b R hl a k.2.1.property k.2.2 I U V f).1,
   fun k => (rank_ok b R hl a k.2.1.property k.2.2 I U V f).2⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
