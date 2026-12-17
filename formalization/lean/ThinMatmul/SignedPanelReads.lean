import ThinMatmul.PanelWork

/-!
Count signed occurrences before cancelling equal terms. The list
of reads retains multiplicity at every subtraction. We use the
weaker width condition n ≤ 2^t already carried by Batch.Ready.
-/
namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery
variable {I D : Type} {t Q s n : Nat}

theorem reads_sum (l : List I) : reads (Form.sum l Form.read) = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change [i] ++ reads (Form.sum l Form.read) = i :: l
    rw [ih]; rfl

variable [DecidableEq D]

theorem expand_reads (alpha : Schedule D) (xs : List (Word t D)) (nd : xs.Nodup)
    (h : Word t D) (S : Mask t) (l : List (Fin t)) (J : Mask t) :
    (reads (expand xs h S l J)).length ≤ 2^l.length * alpha.size^card S := by
  induction l generalizing J with
  | nil =>
    rw [expand,reads_sum,List.length_nil,Nat.pow_zero,Nat.one_mul]
    exact labels_length alpha xs nd h S J
  | cons i l ih =>
    rw [expand,reads,List.length_append,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,
      Nat.mul_two]
    exact Nat.add_le_add (ih J) (ih _)

theorem recovery_reads (alpha : Schedule D) (xs : List (Word t D)) (nd : xs.Nodup)
    (h : Word t D) (S : Mask t) :
    (reads (recover xs h S)).length ≤ 2^card S * alpha.size^card S := by
  have e : ((List.finRange t).filter S).length = card S := List.countP_eq_length_filter.symm
  simpa only [recover,e] using expand_reads alpha xs nd h S ((List.finRange t).filter S)
    (fun _ => false)

namespace Batch
variable {B : Batch Q s n}

def signedForm (B : Batch Q s n) (j : Fin Q) (k : Fin n) :=
  recover (indices B.alpha B.t) (pick (indices B.alpha B.t) B.enough j) (pick B.ss B.room k)

def occurrences (B : Batch Q s n) (j : Fin Q) :=
  ((List.finRange n).map fun k => (reads (B.signedForm j k)).length).sum

theorem Ready.all_reads (r : B.Ready) :
    n * (2^(B.t/2) * B.alpha.size^(B.t/2)) ≤ Q := by
  apply Nat.le_trans _ (Nat.le_of_eq B.many.symm)
  rw [r.alphaSize,← Nat.pow_mul,← Nat.pow_mul]
  apply Nat.le_trans (Nat.mul_le_mul_right _ r.room)
  rw [← Nat.pow_add,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pick_half (B : Batch Q s n) (k : Fin n) :
    card (pick B.ss B.room k) = B.t/2 := by
  have := B.sep.2.1 (pick B.ss B.room k) (List.getElem_mem _)
  omega

theorem per_read (B : Batch Q s n) (j : Fin Q) (k : Fin n) :
    (reads (B.signedForm j k)).length ≤ 2^(B.t/2) * B.alpha.size^(B.t/2) := by
  rw [← B.pick_half k]
  exact recovery_reads B.alpha _ (indices_nodup _ B.nd _) _ _

theorem Ready.per_block (r : B.Ready) (j : Fin Q) : B.occurrences j ≤ Q :=
  Nat.le_trans (fin_sum_le _ _ (B.per_read j)) r.all_reads

theorem Ready.signed_recovery (r : B.Ready) :
    B.recoveryCost ≤ 3 * (Q * (s * Q)) := by
  rw [show 3*(Q*(s*Q)) = Q*(s*(3*Q)) by ac_rfl]
  apply fin_sum_le
  intro j
  apply Nat.mul_le_mul_left
  have e : n * (3*(2^(B.t/2)*B.alpha.size^(B.t/2))) ≤ 3*Q := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ r.all_reads
  refine Nat.le_trans (fin_sum_le _ _ ?_) e
  intro k
  change (B.signedForm j k).cost + (reads (B.signedForm j k)).length ≤ _
  have h := recover_cost B.alpha _ (indices_nodup _ B.nd _)
    (pick (indices B.alpha B.t) B.enough j) (pick B.ss B.room k)
  rw [B.pick_half k,Nat.mul_add,Nat.mul_one] at h
  have hl : 2^(B.t/2) ≤ 2^(B.t/2)*B.alpha.size^(B.t/2) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by rw [r.alphaSize]; decide))
  have hr := B.per_read j k
  unfold signedForm at *
  omega

end Batch
end ThinMatmul.Panel
