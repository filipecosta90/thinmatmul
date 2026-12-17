import MeshReaders

/-! Sum the digital reader matrices over the actual windows and primes. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Trace
open Scale SmoothOrders ShortListScale IntegralPlain
open PackedBranch (Job batches)
open Cascade.Compile (Poly sum_bounded)
variable {n d C A : ℕ} {z : Size}
variable (u : Itinerary z C A n d) (hn : 513≤n) (hd : Φ n ≤ d)
attribute [local csimp] Engine.amount_eq Engine.stretch_eq

def jobs (ts : List Loan) : List Job := ts.flatMap fun t => t.blocks.flatten

theorem jobs_length (ts : List Loan) :
    (jobs ts).length = SingleRun.moves (Loan.trace ts) := by
  have a (bs : List (List Job)) : (batches bs).length = bs.flatten.length := by
    induction bs with
    | nil => rfl
    | cons l bs ih => simp [batches] at ih ⊢
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [jobs,SingleRun.moves,Loan.trace,a] at ih ⊢;exact ih

include hn hd in
theorem short : (jobs u.ts).length ≤ 18*fuel C n d := by
  rw [jobs_length]
  exact (Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
    (u.moves.trans (Nat.mul_le_mul_left 18 (room u hn hd).d_le))

def digitSheets (i : choices n) :=
  (jobs u.ts).map (localDigits ((room u hn hd).selected u i).1 (fuel C n d))

def digitFee := ((indices n).map fun i => ((digitSheets u hn hd i).map Prod.snd).sum).sum

theorem sheet_le (i : choices n) :
    ((digitSheets u hn hd i).map Prod.snd).sum ≤
      18*fuel C n d * (digitCap (fuel C n d) + digitCap (fuel C n d)) := by
  unfold digitSheets
  rw [List.map_map]
  refine le_trans (sum_bounded _ _ ?_) (Nat.mul_le_mul_right _ (short u hn hd))
  intro j hj
  obtain ⟨t,ht,hj⟩ := List.mem_flatMap.mp hj
  obtain ⟨l,hl,hj⟩ := List.mem_flatten.mp hj
  obtain ⟨a,b⟩ := RouteSize.actual u hn hd t ht l hl j hj
  exact localDigits_le _ j a b

theorem digitFee_poly :
    ∃ k : ℕ, ∀ {z : Size} {C A n d : ℕ} (u : Itinerary z C A n d)
      (hn : 513 ≤ n) (hd : Φ n ≤ d),
      digitFee u hn hd ≤ (fuel C n d+2)^k := by
  have x := Poly.linear
  obtain ⟨k,b⟩ := x.mul (((Poly.constant 18).mul x).mul (digit_poly.add digit_poly))
  refine ⟨k,?_⟩
  intro z C A n d u hn hd
  refine le_trans ?_ (b (fuel C n d))
  exact (sum_bounded (indices n) _ (fun i _ => sheet_le u hn hd i)).trans
    (Nat.mul_le_mul_right _ (count (room u hn hd)))

end ThinMatmul.Aspect.Mesh.Trace
