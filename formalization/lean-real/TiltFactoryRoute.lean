import TiltFactoryCharge
import LedgerFull

/-! Match the array used by each priced export to the input layout.
All routing and lane charges use this same packed realization. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders SingleRun ShortListScale Cascade.Compile
open IntegralAlgebra RunLoans
open ChainRows.Prefix.HistoryCost.WireCost.Pool (totalCharge totalCharge_le pathPrice)
open private raw_view from TiltFactoryReceipt
variable {n L t C D N q s I x y k m d M : ℕ}
  {hn : 513 ≤ n} {j : Fin (n+1)} {z : Adaptive}

private theorem change_size {I' x' y' k' m' : ℕ}
    (e : View I x y k m = View I' x' y' k' m') (v : View I' x' y' k' m')
    (ei : I = I') (ex : x = x') (ey : y = y') (ek : k = k') (em : m = m') :
    (e.mpr v).layout.slots.size = v.layout.slots.size := by
  subst I' x' y' k' m'
  rfl

theorem slots (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
    (g : Marks hn d L j M) (i : choices n) (u : Kits hl hd hu g i) :
    (physical hl hd hu g i u).layout.slots.size = (Ports.inputs (plan hl hd hu g)).slots.size := by
  let a := trace hn d j M
  unfold physical
  dsimp only [id]
  refine (change_size _ _ rfl (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) rfl).trans ?_
  refine (change_size _ _ rfl rfl rfl rfl (congrFun (get_record (primes n)
    (IntegralPlain.chosen a)) i)).trans ?_
  rw [raw_view (side_eq L a 1) (side_eq L a 2) (side_eq L a 0)]
  rfl

section
variable {plain : Bool} (b : Packed L (Adaptive.traces hn d z) plain)
  {w : needed n (Adaptive.traces hn d z).lists → ℕ} {p : ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n (Adaptive.traces hn d z).lists) p m w)

noncomputable def traffic :=
  5*wirePrice b+lanePrice b+totalCharge b+carryPrice b

include R in
theorem traffic_le (hn' : n ≤ 8*N)
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    traffic b ≤ transportLimit L D N := by
  rw [Ports.inputs_eq] at sz
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 5 (wirePrice_le b R hn' sz)) (lanePrice_le b R hn' sz))
    ((totalCharge_le b).trans
      (Finset.le_sup (f:=pathPrice) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))))
    (carryPrice_le b R hn' sz)

def placements (N : ℕ) :=
  addressTotal R.1 b N + rowTotal R.1 b + 2 * chartTotal R.1 b N + exportPrice R.1 b N

def placementsLimit (L D N : ℕ) :=
  addressLimit N + rowLimit L D N + 2*chartLimit L D N + exportLimit N

theorem placements_poly (L D : ℕ) : Poly (placementsLimit L D) :=
  ((addressLimit_poly.add (rowLimit_poly L D)).add
    ((Poly.constant 2).mul (chartLimit_poly L D))).add exportLimit_poly

theorem placements_le (good : LiveCap.Timed z b.path.built.path)
    (sm : m ≤ 2^commonBits n) (guard : 2^(n*d) ≤ 8*N)
    (sz : (Ports.inputs b).slots.size ≤ viewBase (scaleCost L) D (8*N)) :
    placements b R N ≤ placementsLimit L D N :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (address_path_charge R.1 b good guard) (row_path_charge R.1 b guard sz))
    (Nat.mul_le_mul_left 2 (chart_path_charge R.1 b guard sz)))
    (exportPrice_le R.1 b good sm guard)

end
end ThinMatmul.BudgetTransfer.Flat.Tilt
