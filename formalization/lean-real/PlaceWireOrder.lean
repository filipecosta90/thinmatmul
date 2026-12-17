import PlaceWireOuter

/-! Construct the schedule consumed by the outer source scan. The
prefix tables and the full final order may be generated independently,
paying at most a second copy of the prefix budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5900
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch)
open MultiState (Coord schedule)
open SingleRun (Three radix)
open BudgetTransfer (Packed)
open SmoothOrders (Reserved needed lengthAt)
variable {n H L μ d p m I J U V s u : ℕ} {plain : Bool} {t : Three n d μ}
  (b : Packed L t plain) {w : needed n t.lists → ℕ}
  (R : Reserved n H (lengthAt n t.lists) p m w)
  {l : List Batch} (hl : l ∈ t.lists)

def fullOrder (n u : ℕ) (l : List Batch) (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ)
    (lookupCost : ℕ) :=
  let t := assemble (active a J U V f) lookupCost (lanes n u l)
  let y := schedule J U V f
  let cells := t.value.pair (keys y)
  (⟨cells,t.bits+8*(t.value.size+1)*(y.length+1)⟩ :
    Invoice (Schedule (More (active (n:=n) (u:=u) (l:=l) a J U V f) ×
      {x // x ∈ schedule J U V f})))

theorem full_order_eq (n u : ℕ) (l : List Batch) (a : Fin 3)
    (J U V : ℕ) (f : Fin s → ℕ) (fee : ℕ) :
    HEq (fullOrder n u l a J U V f fee).value (orders n u l a J U V f) := by
  simp only [fullOrder,orders,assemble_more]
  rfl

include b hl in
theorem full_order_cost (pos : 0 < SingleRun.issued n I l)
    (u : ℕ) (a : Fin 3) (J U V : ℕ) (f : Fin s → ℕ) :
    let zs := targets n l a J U V f
    let ys := schedule J U V f
    let fee := rankFee l.length zs.length (readFee n zs.length.log2)
    (fullOrder n u l a J U V f fee).bits ≤
      totalFee n I u zs.length + 8*(u*I*I+1)*(ys.length+1) := by
  let zs := targets n l a J U V f
  let ys := schedule J U V f
  let B := readFee n zs.length.log2
  let fee := rankFee l.length zs.length B
  let T := assemble (active a J U V f) fee (lanes n u l)
  have h := length_bound b hl
  have hm : 1 + mass l ≤ n^100 := b.batch_sum hl
  have hh : height l ≤ n^100+n^6 := by unfold height;omega
  have hk : fee ≤ readPrice (n^6) zs.length (B+2) 0 + 12*(n^6+2*n) := by
    unfold fee rankFee readPrice
    rw [show B+2+6 = B+8 from rfl]
    omega
  change T.bits + 8*(T.value.size+1)*((schedule J U V f).length+1) ≤ _
  apply Nat.add_le_add
  · have ht := assemble_cost (active a J U V f) fee (lanes n u l)
    have e := Nat.mul_le_mul (lanes_room u pos) (show rate (height l) fee ≤
        rate (n^100+n^6) (readPrice (n^6) zs.length (B+2) 0 + 12*(n^6+2*n)) by
      unfold rate;gcongr)
    have nh := b.path.built.hn
    exact ht.trans ((Nat.add_le_add_left e 2).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 2*n by omega)).trans (Nat.le_add_left ..)))
  · have u1 : T.value.size ≤ u*I*I := by
      rw [show T.value = _ from assemble_more ..]
      exact (more_size _ _).trans (lanes_room u pos)
    gcongr

theorem pair_le {X Y Z I u : ℕ} (hy : 0 < Y) (s : ℕ) :
    8*(u*I*I+1)*(Y+1) ≤ 3*prepareFee s (X+Y+Z) + 4*((u*I*I*Y)*
        findFee l.length (height l) s Y.log2 (readFee n Z.log2) Z) := by
  have a : 8*(Y+1) ≤ prepareFee s (X+Y+Z) := by
    have h : 8*(Y+1) ≤ 32*(X+Y+Z+1) := by gcongr <;> omega
    have k : 8*(Y+1) ≤ expandMax (X+Y+Z) :=
      h.trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
    exact k.trans ((Nat.le_mul_of_pos_left _ (by omega : 0 < s+3)).trans (Nat.le_add_left ..))
  have b : 4 ≤ findFee l.length (height l) s Y.log2 (readFee n Z.log2) Z := by
    unfold findFee;omega
  have e := Nat.mul_le_mul_left (u*I*I*Y) b
  have x := Nat.mul_le_mul_left (u*I*I) hy
  rw [Nat.mul_one] at x
  rw [show 8*(u*I*I+1)*(Y+1) = 8*(u*I*I*Y)+8*(u*I*I)+8*(Y+1) by ring]
  omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
