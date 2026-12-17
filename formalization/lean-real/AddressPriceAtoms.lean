import AddressPriceRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
namespace ThinMatmul.LiveCap.Inventory.Address
open PackedBranch (Job Layout Dots Shapes Plan Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Relabel Frame)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank)
open BlockVariance (Move)
open ReaderSwap (Digit)
open Cascade.Compile (Poly)
variable {m s n k d N b c : ℕ} {hm : 0 < m} {j : Job} {a : RunClock.Config}
  {u : Method (K hm) j} {e : Stamp} {es : List Stamp}
  {X Y Z : Type} {jobs : List Job} {F G : Shapes s} {V W : Dots}
  {q : Plan s jobs F G} {z : Adaptive}


open PackedBranch.Parallel (marks marks_count reserve_len)
open ReaderSwap (allCopies pivotList ordinaryList p rounded mult)
open PackedDigit (cross_length)

/-- A pass through a short ordinal list, inclusive of choosing by
index or searching for the input, and generation of its two axes. -/
def plainSteps (len : ℕ) := 8 * (len + 1)

/-- On old addresses, computing 'digits' classifies each copy by
searching the ordinary and pivot lists. Regenerating the ordinary
list can scan the pivot list once for every copy. We charge these
passes even if a list is reused. -/
def reserveSteps (second : Bool) (hn : 0 < n) (w : ℕ) :=
  let c := (allCopies second n).length
  let t := (pivotList second hn).length
  let o := (ordinaryList second hn).length
  let l := (PackedBranch.Parallel.reserve second hn w).length
  16*((c+1)*((c+1)*(t+1))) + 16*((c+1)*(o+1)) +
    plainSteps l + plainSteps w

def markSteps (second branch : Bool) (_hn : 0 < n) (w : ℕ) :=
  let l := (marks second branch n (rounded second n w)).length
  let width := ReaderSwap.width second branch n
  let returns := ReaderSwap.next second branch n (rounded second n w)
  plainSteps l + plainSteps width + plainSteps returns + 16

def cap (_u : Method (K hm) j) (w : ℕ) := (j.p+2)*(j.p+2)*(w+1)

theorem cap_split (u : Method (K hm) j) (w : ℕ) :
    (u.n+1)*p u.second u.n ≤ cap u w ∧
    (u.n+1)*p u.second u.n*w ≤ cap u w ∧
    w ≤ cap u w ∧ (u.n+1)*(w+1)*(p u.second u.n+1) ≤ cap u w := by
  have ha := ReaderSwap.apart (second:=u.second) u.pos
  rw [u.count] at ha ⊢
  unfold cap
  have hw : w ≤ (j.p+2)*(j.p+2)*(w+1) :=
    (Nat.le_succ w).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hy : (u.n+1)*(j.p+1) ≤ (j.p+2)*(j.p+2) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨hy.trans (Nat.le_mul_of_pos_right _ (by omega)),
    Nat.mul_le_mul hy (Nat.le_succ _),hw,?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) le_rfl)

theorem primitive_budget {r c t o l w : ℕ} (hc : c ≤ r) (ht : t ≤ r)
    (ho : o ≤ r) (hl : l ≤ r) (hw : w ≤ r) :
    16*((c+1)*((c+1)*(t+1))) + 16*((c+1)*(o+1)) +
      plainSteps l + plainSteps w ≤ scan r := by
  have two : (r+1)*(r+1) ≤ (r+1)^4 := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have one : r+1 ≤ (r+1)^4 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) two
  have three : (r+1)*((r+1)*(r+1)) ≤ (r+1)^4 := by
    rw [← pow_two,← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have a : (c+1)*((c+1)*(t+1)) ≤ (r+1)^4 := by apply le_trans _ three; gcongr
  have b : (c+1)*(o+1) ≤ (r+1)^4 := by apply le_trans _ two; gcongr
  unfold plainSteps scan
  omega

theorem reserve_bound (u : Method (K hm) j) (w : ℕ) :
    reserveSteps u.second u.pos w ≤ scan (cap u w) := by
  obtain ⟨a,b,c,_⟩ := cap_split u w
  have e := ReaderSwap.sizes u.second u.n
  rw [mul_comm] at e
  unfold reserveSteps
  simp only [allCopies,cross_length,List.length_finRange,pivotList,List.length_map,
    ReaderSwap.ordinary_length,reserve_len]
  exact primitive_budget a (le_trans (by omega) a) (le_trans (by omega) a) b c

theorem marks_bound (u : Method (K hm) j) (branch : Bool) (w : ℕ) :
    markSteps u.second branch u.pos w ≤ scan (cap u w) := by
  obtain ⟨a,_,_,d⟩ := cap_split u w
  have e := ReaderSwap.sizes u.second u.n
  rw [mul_comm] at e
  have width : ReaderSwap.width u.second branch u.n ≤ cap u w := by
    unfold ReaderSwap.width
    split <;> omega
  have m : mult u.second branch u.n ≤ p u.second u.n + 1 := by
    unfold mult; split <;> omega
  have len : (marks u.second branch u.n (rounded u.second u.n w)).length ≤ cap u w := by
    rw [marks_count (ReaderSwap.ready_rounded u.second u.n w) branch]
    have q := (ReaderSwap.round_loss u.pos u.second w).1
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (q.trans (Nat.le_succ _))) m).trans d
  have next : ReaderSwap.next u.second branch u.n (rounded u.second u.n w) ≤ cap u w := by
    simp only [marks,cross_length,List.length_finRange] at len
    exact (Nat.le_mul_of_pos_left _ (ReaderSwap.width_pos (second:=u.second) (branch:=branch) u.pos)).trans len
  have one : cap u w+1 ≤ (cap u w+1)^4 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  unfold markSteps plainSteps scan
  dsimp only
  omega

theorem move_bound (t : Move) :
    plainSteps t.rows.entries.length ≤ scan (ReaderSwap.mass t.second t.n) := by
  change plainSteps t.rows.size ≤ _
  rw [t.rows_size]
  have one : ReaderSwap.mass t.second t.n+1 ≤ (ReaderSwap.mass t.second t.n+1)^4 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  unfold plainSteps scan
  omega

end ThinMatmul.LiveCap.Inventory.Address
