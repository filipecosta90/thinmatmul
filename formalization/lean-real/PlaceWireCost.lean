import PlaceWire

/-! Complete bit charge for testing a candidate at a physical wire.
The mask uses its own computed coordinates. Each of the three wire
comparisons also pays for a complete coordinate evaluation per column. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedHistory (Batch History)
open PackedRestriction (Slot Dimensions Row Wire Dot Tag returning tags)
open SingleRun (radix)
open ColumnX (grid)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask
  (inputWidth right_fit radix_fit coordSize coordFee coord placed)
open Cascade.Compile (Poly)
variable {P : Dimensions} {n N S D m : ℕ} {l : List Batch} {a : Fin 3}

theorem grid_width (n : ℕ) (hl : l.length ≤ N) (a : Fin 3) (j : ℕ) :
    grid n l a j ≤ 2^(inputWidth n N + 2) := by
  have ht : PackedHistory.lengths (radix n) l a j ≤ N := List.countP_le_length.trans hl
  have le : SingleRun.left n l a j ≤ 2^inputWidth n N := by
    rw [SingleRun.left,PackedRestriction.sizes,radix,← pow_mul,inputWidth]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ ht).trans (Nat.le_add_right ..))
  have ri := right_fit n a j hl
  have h := Nat.div_le_self (SingleRun.out n l a j) (n^20)
  rw [grid,PackedReserve.reserve,PackedReserve.bar,pow_add]
  unfold SingleRun.out PackedRestriction.plus at *
  omega

theorem columns_le (n : ℕ) (l : List Batch) :
    SingleRun.columns (radix n) l ≤ mass l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    change max (PackedHistory.width (radix n) t) (SingleRun.columns (radix n) l) ≤ t.s + mass l
    exact max_le ((PackedHistory.width_spec (SingleRun.radix_size n).1 t).1.trans
      (Nat.le_add_right ..)) (ih.trans (Nat.le_add_left ..))

def run (n N S : ℕ) (x : History l) (a : Fin 3) (q : Dot) (j : Tag l)
    (z : Wire (grid n l) D) : Invoice Bool :=
  let c := fun i => (coord (radix n) x a q i).bits
  let wire := scan c a (placed (radix n) x a q) z
  let mask := Mask.test n N S x a q j
  ⟨wire.value && mask.value, wire.bits + mask.bits + 4⟩

def cost (n N S : ℕ) :=
  let H := inputWidth n N
  fee S (coordFee H N S) (coordSize H N) (H+2) + Mask.price n N S + 4

theorem check [DecidableEq (Wire (grid n l) D)] (hm : 0 < m)
    (pos : ∀ i j, j < D → 0 < P i j)
    (room : BodyColumns.Ready.Room (SingleRun.left n l) (SingleRun.right n l) P D)
    (cap : PackedReserve.Within D P (grid n l)) (point : Slot → Wire (grid n l) D)
    (eq : ∀ u, point u = atPoint D pos cap a u)
    (x : History l) {q : Dot} (hq : q ∈ returning D (SingleRun.right n l) a)
    {j : Tag l} (hj : j ∈ tags (radix n) l) (z : Wire (grid n l) D)
    (hl : l.length ≤ N) (hs : mass l ≤ S) (len : D = SingleRun.columns (radix n) l) :
    (run n N S x a q j z).value = Recover.detect hm (radix n) a point x q j z ∧
      (run n N S x a q j z).bits ≤ cost n N S := by
  let v := placed (radix n) x a q
  let c := fun i => (coord (radix n) x a q i).bits
  have hb := (SingleRun.radix_size n).1
  have wide : PackedRestriction.Wide (radix n) l D := SingleRun.columns_spec.mpr len.ge
  have ok : BodyColumns.Ready.valid D (SingleRun.left n l) (SingleRun.right n l) a v := by
    unfold v
    rw [Mask.placed_eq]
    exact PackedRestriction.place_mem hb wide x a q hq
  have at_slot : (scan c a v z).value = decide (point v = z) := by
    apply Bool.eq_iff_iff.mpr
    rw [scan_eq c pos room cap a v ok z,eq]
    exact ⟨fun e => decide_eq_true e,of_decide_eq_true⟩
  obtain ⟨base,mask,coordPrice⟩ := Mask.selected hm point x hq hj z hl hs
  have sb := (Mask.coord_ok hb (radix_fit n N) x a hl hs (Mask.dot_bound hl hq)).1
  have price := scan_cost c a v z coordPrice sb (grid_width n hl)
  have dd : D ≤ S := len.le.trans ((columns_le _ _).trans hs)
  constructor
  · exact (congrArg (fun w => w && (Mask.test n N S x a q j).value) at_slot).trans base
  · refine Nat.add_le_add_right (Nat.add_le_add (price.trans ?_) mask) 4
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 3
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ dd) 2)) 12

theorem cost_poly : Poly (fun n => cost n (n^6) (n^100)) := by
  have c := Poly.constant
  have e : Poly Population.ell := by
    refine ⟨1,fun n => ?_⟩
    rw [pow_one,Population.ell]; have := Nat.log2_le_self (n-1);omega
  have n := Poly.linear.power 6
  have s := Poly.linear.power 100
  have a := (c 40).mul e
  have h : Poly (fun i => inputWidth i (i^6)) := (a.mul n).add a
  obtain ⟨z,w,_⟩ := Mask.field_poly h n s
  have b := (((z.add (c 1)).add ((h.add (c 2)).add (c 1))).add (c 6)).power 2
  have line := (c 2).add (s.mul (w.add ((c 8).mul b)))
  exact ((((c 3).mul line).add (c 12)).add Mask.price_poly).add (c 4)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
