import Adaptive
import LiveFund

/-! Per-root shared widths and the quotient are independent choices.
All that matters for the next application of the invariant is how much
of the held dot was retained. -/
namespace ThinMatmul.LiveCap
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open ReaderPolicy (Retention)
open ReaderSwap (rounded)
variable {u : Method (K hm) j} {w : Fin j.batch.s → ℕ} {A B Q : ℕ}

theorem batch_bound (a : Layout s j) : j.batch.s ≤ s := by
  simpa using Fintype.card_le_of_injective a.position a.position_injective

theorem width_bound (u : Method (K hm) j) (small : j.p+1 ≤ n^2) :
    u.n+1 ≤ n^2 := by
  have e := ReaderSwap.apart (second:=u.second) u.pos
  rw [← u.count] at small
  omega

def single (hn : 513 ≤ n) (u : Method (K hm) j) (small : j.p+1 ≤ n^2)
    (v : ℕ) (low : n^91 ≤ v) : Retention n where
  initial := (u.n+1)*v
  kept := (u.n+1)*rounded u.second u.n v
  roots := 1
  pos := Nat.mul_pos (Nat.succ_pos _) ((Nat.pow_pos (by omega : 0 < n)).trans_le low)
  less := Nat.mul_le_mul_left _ (ReaderSwap.round_loss u.pos u.second v).1
  loss := by
    have chunk : ReaderSwap.chunk u.second u.n ≤ n^10 := by
      refine (ReaderSwap.chunk_bound _ _).trans ?_
      refine (Nat.mul_le_mul (show 2 ≤ n by omega)
        (Nat.pow_le_pow_left (width_bound u small) 3)).trans ?_
      rw [← pow_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by decide)
    have h := (ReaderSwap.round_loss u.pos u.second v).2
    rw [← Nat.mul_sub,Nat.one_mul,Nat.mul_left_comm,Nat.mul_left_comm (n^10)]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul low
      (show v-rounded u.second u.n v ≤ n^10 by omega)).trans_eq (Nat.mul_comm ..))

theorem round_bound (hn : 513 ≤ n) (u : Method (K hm) j)
    (small : j.p+1 ≤ n^2) (few : j.batch.s ≤ 2*n^5) (low : ∀ i, n^91 ≤ w i) :
    n^74*(u.extra w-u.back w) ≤ u.extra w := by
  let xs := List.ofFn fun i => single hn u small (w i) (low i)
  have a := Retention.total_eq xs
  have b : (Retention.total xs).roots ≤ 8*n^6 := by
    rw [a.2.2]
    have e : (xs.map Retention.roots).sum = j.batch.s := by
      rw [show xs.map Retention.roots = List.ofFn (fun _ : Fin j.batch.s => (1:ℕ)) by
        rw [show xs = _ from rfl,List.map_ofFn]; rfl]
      simp
    rw [e]
    exact few.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide)))
  have t := ratio hn _ b
  rw [a.1,a.2.1] at t
  simp only [xs,List.map_ofFn] at t
  exact t

theorem pay_margin (hn : 513 ≤ n) (V Q e b p : ℕ)
    (left : Q*(e*p) ≤ V) (room : n^74*(V-Q*(e*p)) ≤ V)
    (ratio : n^74*(e-b) ≤ e) :
    (n^70-1)*V ≤ n^70*(Q*(b*p)) := by
  have h : n^74*(Q*(e*p)-Q*(b*p)) ≤ V := by
    rw [← Nat.mul_sub,← Nat.sub_mul,Nat.mul_left_comm,← Nat.mul_assoc (n^74)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ratio)).trans left
  have le : 2*n^70 ≤ n^74 := by
    refine (Nat.mul_le_mul_right _ (show 2 ≤ n by omega)).trans ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have l := (Nat.mul_le_mul_right _ le).trans h
  have r := (Nat.mul_le_mul_right _ le).trans room
  rw [Nat.mul_sub,Nat.mul_assoc,Nat.mul_assoc] at l r
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem pays (hn : 513 ≤ n) (few : s ≤ 2*n^5) (small : j.p+1 ≤ n^2)
    (a : Layout s j) (f : Frame (K hm) j V)
    (low : ∀ i, n^91 ≤ f.widths i)
    (room : n^74*(V j.batch.held - f.Q*f.method.cost f.widths) ≤ V j.batch.held)
    (h : PackedHistory.Rank j.batch) : Pays n j V (f.leave a h) := by
  have cost : f.Q*f.method.cost f.widths ≤ V j.batch.held := by
    have le := Fintype.card_le_of_injective _ (f.openAt.inj j.batch.held)
    simpa [PackedBranch.place] using le
  rw [Method.cost_eq] at cost room
  have keep := pay_margin hn _ _ _ _ _ cost room
    (round_bound hn f.method small ((batch_bound a).trans few) low)
  intro i
  by_cases hi : i = j.batch.held
  · subst i
    simp only [Frame.leave,Method.give_eq,Job.before,Job.after,PackedBranch.place,↓reduceIte]
    refine (Nat.le_of_eq ?_).trans ((Nat.mul_le_mul_right j.exit keep).trans_eq ?_) <;> ac_rfl
  · simp only [Frame.leave,Job.before,Job.after,PackedBranch.place,hi,↓reduceIte]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

end
end ThinMatmul.LiveCap
