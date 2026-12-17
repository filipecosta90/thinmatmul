import WindowRecordFlow

/-! Uniform dimensions for modular evaluation along every branch of a
selected block. The price of locating one pair of ports can be supplied
on the actual selected recipes alone. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
set_option exponentiation.threshold 16000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open LiveCap LiveCap.Inventory
open VectorBranch
open Modular (exact_recipes)
open Cascade.Compile (Poly)
attribute [local instance high] wired
variable {m n d s H N T : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

/-- The degree, expression length, word length and entry fee have a
single common polynomial bound. -/
def digitBase (N T : ℕ) := N^2456 + (N^29+1) + T
def digitFee (N T : ℕ) :=
  N^2068 * (pairLimit (2*N) (N^1001) (digitBase N T) + 8) + 1

theorem digitFee_poly {T : ℕ → ℕ} (t : Poly T) :
    Poly (fun i => digitFee i (T i)) := by
  have n := Poly.linear
  have c := Poly.constant
  have cap : Poly (fun i => digitBase i (T i)) :=
    ((n.power 2456).add ((n.power 29).add (c 1))).add t
  have g := pageLimit_poly (n.power 1001) cap
  have a := (c 2).mul n
  exact ((n.power 2068).mul (((a.mul (g.add g)).add ((c 8).mul a)).add (c 8))).add (c 1)

theorem digit_sizes (hn : 513 ≤ n) (hd : n ≤ d) (room : 2^(n*d) ≤ N)
    (sm : m ≤ 2^SmoothOrders.commonBits n) :
    d ≤ N ∧ 2^(1001*d) ≤ N^1001 ∧ m ≤ N^2456 := by
  have small : d ≤ N := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_mul_of_pos_left _ (by omega : 0 < n))).trans room)
  have pp : 2^(1001*d) ≤ N^1001 := by
    refine le_trans ?_ (Nat.pow_le_pow_left room _)
    rw [← pow_mul,mul_comm 1001]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by omega)))
  refine ⟨small,pp,sm.trans (le_trans ?_ (Nat.pow_le_pow_left room _))⟩
  rw [← pow_mul,mul_comm _ 2456,SmoothOrders.commonBits,mul_assoc 2456]
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    ((BlockVariance.parameters hn).2.1.trans ((BlockVariance.parameters hn).2.2.trans hd)))

theorem selected_billed (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < H)
    (ok : Pooled jobs H V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j)
    (f : Flow (K hm) s (returned jobs H V) q u.kept) (ready : Routed.Ready n f)
    (hit : Inventory.select hm u.hn z q pos ok = some ⟨u.kept,u.fits,f⟩)
    (p : Placements hm) (hp : ∀ r ∈ sequences hm f, ∀ a b i k, p r a b i k ≤ T) :
    ∃ fee, selectedRows hm u.hn z q pos ok (digitBase N T) p =
        some (rowsOf ((sequences hm f).map Recipe.emit),fee) ∧
      fee ≤ digitFee N T ∧
      ∀ r ∈ sequences hm f, ∃ h : ExactMethod r.method,
        ∀ a, legal n (digitBase N T) r.method h (r.widths a) := by
  have hn := u.hn
  have cap : ∀ j ∈ jobs, Routed.Room n (2^(1001*d)) j :=
    fun j hj => Routed.job (by omega) hd le_rfl (size j hj)
  obtain ⟨dN,pp,rr⟩ := digit_sizes hn hd room sm
  have fit (r : Recipe hm) (hr : r ∈ sequences hm f) : r.Fits (2*N) n (N^1001) := by
    obtain ⟨rs,w⟩ := recipes_fit f ready cap r hr
    exact ⟨rs.trans (u.narrow.trans (Nat.mul_le_mul_left 2 dN)),
      fun a => ⟨(w a).1,(w a).2.trans pp⟩⟩
  have exacts := exact_recipes u.hn z q pos ok ⟨u.kept,u.fits,f⟩ hit
  have plus : n^29+1 ≤ digitBase N T :=
    (Nat.add_le_add_right (Nat.pow_le_pow_left (hd.trans dN) 29) 1).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  have small : m ≤ digitBase N T := rr.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have price : T ≤ digitBase N T := Nat.le_add_left ..
  obtain ⟨correct,bill,safe⟩ := denseTrace_ok hn plus small p (sequences hm f)
    (fun r hr => (exacts r hr).1) (fun r hr => (exacts r hr).2)
    fit (fun r hr a b i k => (hp r hr a b i k).trans price)
  rw [selectedRows_some hm u.hn z q pos ok _ p _ hit]
  refine ⟨_,?_,bill.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((count f).trans (addresses_le u mark room))) 1),fun r hr => ⟨_,safe r hr⟩⟩
  rw [← correct]

theorem selected_exact (cross : LiveChart.Front.Crossing) (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (Adaptive.cfg n z) u.chunk q) {x : Pools} (pos : 0 < n^50)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N)
    (hd : n ≤ d) (sm : m ≤ 2^SmoothOrders.commonBits n)
    (size : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j)
    (p : Placements hm) (hp : ∀ r, ∀ a b i k, p r a b i k ≤ T) :
    ∃ rows fee, selectedRows hm u.hn z q pos ok (digitBase N T) p = some (rows,fee) ∧
      (generate hm u.hn z q pos ok).map rowsOf = some rows ∧ fee ≤ digitFee N T := by
  obtain ⟨f,hf,h,_⟩ := Inventory.exact_payload cross hm u mark pos ok room
  obtain ⟨fee,eq,bill,_⟩ := selected_billed hm u mark pos ok room hd sm size f h.1 hf
    p (fun r _ => hp r)
  refine ⟨_,fee,eq,?_,bill⟩
  rw [generate_eq,hf]
  rfl

end ThinMatmul.IntegralAlgebra.Recover
