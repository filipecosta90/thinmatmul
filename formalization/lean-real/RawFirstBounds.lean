import VectorWire
import PowerRegGuard
import PowerStop

/-! Common, input-independent degree for first-network construction.
At most two complete filtered word lists are considered at any time. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 450000

namespace ThinMatmul.BudgetTransfer.Flat
open WindowPower ShortListScale IntegralPlain SmoothOrders WeightedScan
open Cascade.Compile (Poly)
variable {m n C d q D N I x y k u v t : ℕ}

private theorem all_words {A : Type} (l : List (Band A ℚ)) (s : Schedule A)
    (t : ℕ) (g : ℚ) (n : ℕ) :
    (cacheSlots l s t g n).length ≤ visits l * (s.size^t + s.size^t) := by
  rw [cacheSlots_length,cache_size]
  unfold visits
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ih
    unfold Cutoff.stored
    rw [List.length_append]
    unfold requested
    refine Nat.add_le_add (List.length_filter_le _ _ |>.trans ?_) (List.length_filter_le _ _ |>.trans ?_)
    all_goals exact (ScanCircuit.words_length s.entries t).le

def firstBase (C D N : ℕ) :=
  let b := regBound C D N
  b + N^C + C*N + N*N + N^(3*C+2)*(b+b)

theorem firstBase_poly (C D : ℕ) : Poly (firstBase C D) := by
  have b := regBound_poly C D
  have p := Poly.linear
  exact ((((b.add (p.power C)).add ((Poly.constant C).mul p)).add (p.mul p)).add
    ((p.power (3*C+2)).mul (b.add b)))

theorem Data.first_guard (a : Data I x y k m) (hn : 513 ≤ n)
    (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (s : Fits I x y k) (size : m ≤ 2^commonBits n) (h : a.Valid n d C) (_room : q ≤ u*v)
    (fit : 2^(n*q) ≤ N) (hu : u ≤ N) (hv : v ≤ N)
    (sizes : I^t ≤ N^D ∧ x^t ≤ N^D ∧ y^t ≤ N^D)
    (su : a.u ≤ regBound C D N) (sv : a.v ≤ regBound C D N) :
    let M := firstBase C D N
    2 ≤ M ∧ 2304*t ≤ M ∧ a.j^t ≤ M ∧ a.s^t ≤ M ∧ a.X.length ≤ M ∧ a.bs.length ≤ M ∧
    u*v ≤ M ∧ a.s ≤ M ∧ I^t ≤ M ∧ x^t ≤ M ∧ y^t ≤ M ∧ a.r^t ≤ M ∧
    (cacheSlots a.bs a.layout.slots t (ratio n d) n).length ≤ M := by
  obtain ⟨sm,_,le⟩ := guarded_power p fit
  obtain ⟨up,i,x,y,_,_,_,r,slot,_,_,count,_⟩ := a.reg_guard hn hc p s size h fit hu hv sizes su sv
  obtain ⟨bands,visits⟩ := a.interval_bounds h hn hc le
  have full : a.layout.slots.size^t ≤ regBound C D N := by
    apply (Nat.pow_le_pow_left (FixedTests.fits a.layout.slots) t).trans
    apply (a.slots_room h p sm sizes).trans
    unfold regBound
    omega
  have hp : a.s^t ≤ regBound C D N := by simpa only [layout,Schedule.size_fin] using full
  have cost := (all_words a.bs a.layout.slots t (ratio n d) n).trans
    (Nat.mul_le_mul visits (Nat.add_le_add full full))
  have xp := (Nat.pow_le_pow_left a.orig_le_slots t).trans hp
  have steps := h.steps.trans (Nat.pow_le_pow_left le _)
  have uv := Nat.mul_le_mul hu hv
  dsimp only [firstBase]
  omega

end ThinMatmul.BudgetTransfer.Flat
