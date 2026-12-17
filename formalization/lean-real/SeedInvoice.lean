import SeedPaid
import TraceBudget

/-! The routing record for a single split block contains its stored
clock-tree size and the actual replay tape for all three injections. -/
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
set_option autoImplicit false
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Group Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
open Computed.Storage (slots slots_le returned_compiled)
open Cascade.Compile
open LiveChart (Realizes)
variable {m n d s N : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {x : Pools}

structure Slip where
  words : ℕ
  code : Option (List Tape.Cell)

def Slip.run (v : Slip) := Tape.run (v.code.getD []) (0,[],[],[])
def Slip.fee (v : Slip) := 1 + v.words + (v.run.2 + v.run.2)

def ticket (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (q : Plan s jobs F G)
    {x : Pools} (ok : Pooled jobs (n^50) V x) : Slip :=
  ⟨slots q, file hm hn z q (Nat.pow_pos (by omega)) ok⟩

def blockLimit (N : ℕ) := 1 + (6*N+2)*N^2068 + (Tape.budget N + Tape.budget N)

theorem blockLimit_poly : Poly blockLimit := by
  open Poly in
  have t : Poly Tape.budget :=
    (constant _).mul ((constant _).mul (((linear.power _).mul
      (((linear.power _).mul ((linear.power _).add (constant _))).add (constant _))).add
        (constant _)))
  exact (Poly.constant _).add ((((Poly.constant _).mul Poly.linear).add (Poly.constant _)).mul
    (Poly.linear.power _)) |>.add (t.add t)

theorem leaves (q : Plan s jobs F G) (st : ClockPlan.Stable q) :
    SingleRun.ranks (jobs.map Job.batch) ≤ 2^(s*jobs.length) := by
  induction q with
  | done => simp [SingleRun.ranks]
  | @fork j l G a branch ih =>
    let h : PackedHistory.Rank j.batch := ⟨0,PackedHistory.bin_pos j.batch.fit⟩
    have b : j.batch.M ≤ 2^s := (PackedHistory.bin_le ..).trans
      (Nat.pow_le_pow_right (by decide) (batch_bound a))
    rw [List.length_cons,Nat.mul_succ,pow_add,mul_comm]
    exact Nat.mul_le_mul b (ih h (st h))
  | sort => contradiction

set_option exponentiation.threshold 22000 in
theorem word_bound (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (room : 2^(n*d) ≤ N) : slots q ≤ (6*N+2)*N^2068 := by
  have hp : 0 < d := Nat.pos_of_mul_pos_left (u.hs.trans_le u.narrow)
  have dn : d ≤ N := (Nat.lt_two_pow_self (n:=d)).le.trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left d
      (show 0 < n by have := u.hn; omega))).trans room)
  have nn : n ≤ N := (Nat.lt_two_pow_self (n:=n)).le.trans
    ((Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n hp)).trans room)
  have rank : SingleRun.ranks (jobs.map Job.batch) ≤ N^2048 := by
    refine (leaves q mark.stable).trans (le_trans ?_ (Nat.pow_le_pow_left room 2048))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by
      have := u.product mark
      have := u.scale_bound
      omega)
  refine (slots_le q).trans ?_
  rw [mul_assoc]
  apply Nat.mul_le_mul (show 3*s+2 ≤ 6*N+2 by have := u.narrow; omega)
  exact (Nat.mul_le_mul ((u.few_plus mark).trans (Nat.pow_le_pow_left nn _)) rank).trans_eq
    (pow_add N 20 2048).symm

theorem ticket_exact (hm : 0 < m) (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q)
    (ok : Pooled jobs (n^50) V x) (room : 2^(n*d) ≤ N) :
    let v := ticket hm u.hn z q ok
    v.fee ≤ blockLimit N ∧
    ∃ f : Flow (K hm) s (returned jobs (n^50) V) q u.kept,
      select hm u.hn z q (Nat.pow_pos (by have := u.hn; omega)) ok = some ⟨u.kept,u.fits,f⟩ ∧
      Realizes n d (Flow.Crop.mk u.kept u.fits f) ∧ Bounded N (book f) ∧ v.code.isSome ∧
      v.run.1 = (0,[],[],book f) := by
  obtain ⟨f,h,real,bounded,t,eq,read,small⟩ :=
    compiled_site hm u mark (Nat.pow_pos (by have := u.hn; omega)) ok room
  rw [fast_eq] at h
  simp only [ticket,Slip.fee,Slip.run,eq,Option.getD_some]
  exact ⟨Nat.add_le_add (Nat.add_le_add_left (word_bound u mark room) _) (Nat.add_le_add small small),
    f,h,real,bounded,rfl,read⟩
end ThinMatmul.LiveCap.Inventory
