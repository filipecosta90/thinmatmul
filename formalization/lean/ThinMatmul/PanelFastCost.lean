import ThinMatmul.PanelFast
import ThinMatmul.PanelDimensions

/-!
# Operation count for shared-scan batches

A signed recovery costs one addition or subtraction per internal
node and at most one subtraction per read. Feed inputs are formed
only on the marked rows of the long scan. We include both the product
and the scatter charge for every wire.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery
universe u
variable {K : Type u} [CommRing K] {a b n Q s : Nat}

theorem sum_le_uniform {I : Type} (l : List I) (f : I → Nat) (r : Nat)
    (h : ∀ i, f i ≤ r) : (l.map f).sum ≤ l.length*r := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem fin_sum_le {m : Nat} (f : Fin m → Nat) (r : Nat)
    (h : ∀ i, f i ≤ r) : ((List.finRange m).map f).sum ≤ m*r := by
  simpa using sum_le_uniform (List.finRange m) f r h

namespace Batch
variable (B : Batch Q s n)

def recoveryCost :=
  ((List.finRange Q).map fun j =>
    s * ((List.finRange n).map fun k =>
      let f := recover (indices B.alpha B.t) (pick (indices B.alpha B.t) B.enough j)
        (pick B.ss B.room k)
      f.cost + (reads f).length).sum).sum

theorem recovery_bound :
    B.recoveryCost ≤ Q * (s * (n * (2 * (2^B.t * (B.alpha.size^B.t+1))))) := by
  unfold recoveryCost
  apply fin_sum_le
  intro j
  apply Nat.mul_le_mul_left
  apply fin_sum_le
  intro k
  let h := pick (indices B.alpha B.t) B.enough j
  let S := pick B.ss B.room k
  let f := recover (indices B.alpha B.t) h S
  have h1 := reads_cost f
  have h2 : f.cost + 1 ≤ 2^B.t * (B.alpha.size^B.t+1) := by
    have card_le : card S ≤ B.t := by have := card_compl S; omega
    have pos : 0 < B.alpha.size := by
      have := List.length_pos_of_mem (B.alpha.covers B.z)
      exact this
    exact Nat.le_trans (recover_cost B.alpha _ (indices_nodup _ B.nd _) h S)
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) card_le)
        (Nat.add_le_add_right (Nat.pow_le_pow_right pos card_le) _))
  change f.cost + (reads f).length ≤ _
  omega

variable {B}

theorem Ready.dims (r : B.Ready) :
    B.t ≤ s*s ∧ B.d ≤ Q ∧ Q ≤ 8^B.d ∧ n ≤ s ∧
    n * (2^B.t * (B.alpha.size^B.t+1)) ≤ s :=
  dimension_facts r.alphaSize r.width r.size B.many B.side r.room

theorem Ready.full (r : B.Ready) : B.alpha.size^B.d = s*s := by
  have : B.d/2 + B.d/2 = B.d := by have := r.size; omega
  exact (congrArg (B.alpha.size^·) this).symm.trans
    ((Nat.pow_add ..).trans (congrArg (fun i => i*i) B.side.symm))

theorem Ready.large (r : B.Ready) : 16^8 ≤ B.alpha.size := by
  rw [r.alphaSize]
  decide

theorem Ready.storage_length (r : B.Ready) :
    Q ≤ (storage B.alpha B.t).length ∧ (storage B.alpha B.t).length ≤ 2*Q := by
  rw [storage,List.length_append,List.length_map,indices_size,← B.many]
  have h := extra_bound B.alpha r.large B.t
  rw [← B.many] at h
  have e := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) h
  omega

theorem Ready.codes (r : B.Ready) : ∃ P : B.Pair K, P.Valid := by
  obtain ⟨c,hc⟩ := shared_scanner (K := K) B.alpha B.nd r.large B.sep.1
    (B := (indices B.alpha B.d).length) (by rw [indices_size,r.full]; exact r.dims.1)
  have dp : 0 < B.d := by have := r.size; have := B.sep.1; omega
  obtain ⟨e,he⟩ := shared_scanner (K := K) B.alpha B.nd r.large dp
    (Nat.le_trans r.dims.2.1 r.storage_length.1)
  exact ⟨⟨c,e⟩,hc,he⟩

def Pair.work (P : B.Pair K) :=
  P.small.forwardCost + 2 * P.big.forwardCost + P.big.backwardCost +
  (storage B.alpha B.t).length * ((extra B.alpha B.d).length * Q) +
  2 * B.cost + B.recoveryCost

theorem Ready.products (r : B.Ready) : B.cost ≤ 4 * (Q*s*s) := by
  apply Nat.le_of_mul_le_mul_right _ B.pn
  apply Nat.le_trans r.budget
  rw [Nat.mul_comm 4,Nat.mul_assoc (Q*s*s) 4]
  exact Nat.mul_le_mul_left _ (by have := B.pn; omega)

theorem Ready.recovery (r : B.Ready) : B.recoveryCost ≤ 2 * (Q*s*s) := by
  refine Nat.le_trans B.recovery_bound ?_
  calc
    _ = 2 * (Q*s*(n*(2^B.t * (B.alpha.size^B.t+1)))) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r.dims.2.2.2.2)

theorem Ready.feed (r : B.Ready) :
    (storage B.alpha B.t).length * ((extra B.alpha B.d).length * Q) ≤ 2*(Q*s*s) := by
  have e := Nat.le_trans (Nat.mul_le_mul_left _ r.dims.2.2.1)
    (extra_bound B.alpha r.large B.d)
  rw [r.full] at e
  exact Nat.le_trans (Nat.mul_le_mul r.storage_length.2 e) (by exact Nat.le_of_eq (by ac_rfl))

theorem Pair.work_bound (P : B.Pair K) (r : B.Ready) (ok : P.Valid) :
    P.work ≤ 8000000000 * (Q*s*s) := by
  have x : P.small.forwardCost ≤ 1000000000 * (Q*s*s) := by
    have e := ok.1.1
    apply Nat.le_trans e
    rw [indices_size,r.full,← B.many]
    exact Nat.le_of_eq (by ac_rfl)
  have f : 1000000000 * (storage B.alpha B.t).length * B.alpha.size^B.d ≤
      2000000000 * (Q*s*s) := by
    rw [r.full]
    apply Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ r.storage_length.2))
    rw [show 2000000000 = 1000000000 * 2 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have y := Nat.le_trans ok.2.1 f
  have z := Nat.le_trans ok.2.2.1 f
  have := r.products
  have := r.feed
  have := r.recovery
  unfold Pair.work
  omega

end Batch
end ThinMatmul.Panel

namespace ThinMatmul.Panel
open Lean.Grind
universe u
variable {K : Type u} [CommRing K] {a b n Q s : Nat} {R : Plan a b n}

def Fast.work (F : Fast K R) : Nat :=
  match F with
  | .direct => 2*(a*b*n)
  | .tiled (Q := Q) (s := s) _ P =>
    (Batch.tileList a b Q s).length * P.work + a*n*count b s

theorem pad_le_two (h : s ≤ a) : count a s * s ≤ 2*a := by
  rw [count,Nat.succ_mul]
  have := Nat.div_mul_le_self a s
  omega

theorem fast_tiled_work (B : Batch Q s n) (P : B.Pair K)
    (ready : B.Ready) (ok : P.Valid) (ha : Q*s ≤ a) (hb : s ≤ b) :
    (Fast.tiled B P : Fast K (Plan.tiled B : Plan a b n)).work ≤
      100000000000 * a*b := by
  have tiles : count a (Q*s) * count b s * (Q*s*s) ≤ (2*a)*(2*b) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul (pad_le_two ha) (pad_le_two hb))
    ac_rfl
  have add : a*n*count b s ≤ a*(2*b) := by
    rw [Nat.mul_assoc,Nat.mul_comm n]
    exact Nat.mul_le_mul_left a (Nat.le_trans
      (Nat.mul_le_mul_left _ ready.dims.2.2.2.1) (pad_le_two hb))
  rw [Fast.work,Batch.tileList_length]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (P.work_bound ready ok)) add)
  rw [← Nat.mul_assoc, Nat.mul_comm _ 8000000000, Nat.mul_assoc 8000000000]
  exact Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ tiles) _) (by grind)

end ThinMatmul.Panel
