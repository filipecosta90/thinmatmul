import PlaceWireLanes

/-! The physical lane schedule, quotient copy count and returned
copy count are obtained from the same two materialized lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra.ColumnX (grid)
open PackedHistory (Batch)
open PackedRestriction (Tag tags wires Wire)
open SingleRun (radix price issued ranks)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
variable {n W I u d : ℕ} {l : List Batch}

def setupD (n I u : ℕ) (l : List Batch) (d : ℕ) :=
  let t := wheel n l d
  let a := wrap u t
  let h := rows l
  let r := h.value.length
  let w := t.value.length
  let j := I/w
  (⟨(a.value,j,r*j),a.bits+h.ops*(2*height l+1)^2+
       64*(I+u+w+r+10)^3 + 4*l.length+4⟩ :
    Invoice (List (Fin u × {j // j ∈ tags (radix n) l} × Wire (grid n l) d) × ℕ × ℕ))

def alignD (n I u : ℕ) (l : List Batch) (d : ℕ) (_e : d = arity n l) :
    Invoice (List (School n u l) × ℕ × ℕ) :=
  by subst d;exact setupD n I u l (arity n l)

theorem alignD_ok (n I u : ℕ) (l : List Batch) (d : ℕ) (e : d = arity n l) :
    alignD n I u l d e = setupD n I u l (arity n l) := by subst d;rfl

def setup (n I u : ℕ) (l : List Batch) :
    Invoice (List (School n u l) × ℕ × ℕ) :=
  let t := span (radix n) l
  let g := alignD n I u l t.value (span_eq ..)
  ⟨g.value,g.bits+t.bits⟩

theorem setup_ok (n I u : ℕ) (l : List Batch) :
    (setup n I u l).value =
      ((lanes n u l).entries,I / price n l,issued n I l) := by
  simp only [setup,alignD_ok,setupD,wrap,rows_eq,PackedHistory.all_length,wheel_count]
  rw [wheel_eq]
  rfl

def outerPrice (n W : ℕ) :=
  let H := n^100+n^6
  wheelPrice n W + expandMax W + 32*H*W*(2*H+1)^2 +
    64*(W+W+W+W+10)^3 + 4*n^6+4+clockFee (inputWidth n (n^6)) (n^6) (n^100)

theorem positive_price (pos : 0 < issued n I l) : 0 < price n l := by
  by_contra! bad
  simp [issued,show price n l = 0 by omega] at pos

theorem setup_le (hl : l.length ≤ n^6) (hs : 1+mass l ≤ n^100)
    (hi : I ≤ W) (hu : u ≤ W) (pos : 0 < issued n I l) :
    (setup n I u l).bits ≤ outerPrice n W := by
  obtain ⟨hp,hr⟩ := rank_budget pos
  have ep := hp.trans hi
  have er := hr.trans hi
  have hs' : mass l ≤ n^100 := by omega
  have ht : height l ≤ n^100+n^6 := by unfold height;omega
  have count : (rows l).ops ≤ 32*(n^100+n^6)*W :=
    (rows_cost _).1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht) er)
  have w := wheel_le hl hs' (positive_price pos) ep
  have e : expandFee u (price n l) ≤ expandMax W := by
    have x := (Nat.log2_le_self _).trans hu
    have y := (Nat.log2_le_self _).trans ep
    unfold expandFee expandMax
    gcongr
  have z := span_cost n l hl hs'
  have r : (l.map PackedHistory.Batch.M).prod ≤ W := er
  simp only [setup,alignD_ok,setupD,wrap,rows_eq,PackedHistory.all_length,wheel_count,outerPrice]
  gcongr

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
