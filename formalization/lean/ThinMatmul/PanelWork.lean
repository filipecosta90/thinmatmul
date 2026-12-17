import ThinMatmul.PanelFastCost

/-!
# The narrow-panel bound with shared scans

For every positive width v with v^262144 ≤ min(a,b), one panel
plan works with all coefficient rings. Its shared-scan realization
uses at most 10^11 ab arithmetic operations. The product count is
charged on the same plan and includes padding.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery
universe u
variable {p a b n Q s m t d : Nat}

theorem ready_batch (pval : p = 2^32) (pos : 0 < n) (mp : 0 < m) (room : n ≤ 2^m)
    (width : t = 16*m) (size : d = 512*t)
    (many : Q = p^t) (side : s = p^(d/2)) :
    ∃ B : Batch Q s n, B.Ready := by
  let alpha := Schedule.fin p
  have np : 0 < p := by rw [pval]; decide
  have hd : alpha.entries.Nodup := List.nodup_finRange _
  have ap : alpha.size = p := Schedule.size_fin _
  have pq : 0 < Q := by rw [many]; exact Nat.pow_pos np
  have ps : 0 < s := by rw [side]; exact Nat.pow_pos np
  have large : 16^8 ≤ alpha.size := by rw [ap,pval]; decide
  have room' : n ≤ 2^t := Nat.le_trans room (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ss,len,distinct,sep⟩ := masks m mp width
  obtain ⟨C,half,far⟩ := layout_masks alpha (ap.trans pval) (t := t) (by omega) size
  let B : Batch Q s n :=
    ⟨p,alpha,⟨0,np⟩,hd,t,d,ss,C,distinct,sep,half,by rw [len]; exact room,
      by rw [ap,many],by rw [ap,side],pq,ps,pos⟩
  refine ⟨B,ap.trans pval,show 16 ≤ t by omega,size,room',far,reduce_fraction pos room' ?_⟩
  have dims : Q*s*s = alpha.size^t * alpha.size^d := by
    rw [ap,many,side,Nat.mul_assoc,← Nat.pow_add, show d/2+d/2 = d by omega]
  rw [dims]
  change (wires alpha (indices alpha d) (indices alpha t) C).length * _ ≤ _
  rw [wires_size]
  exact joint_budget (Nat.pow_pos (by decide)) (storage_bound alpha large t)
    (slots_relative _ _ C alpha B.z (by omega) size (indices_size ..) (indices_size ..)
      (fun j _ h _ => far j h))

/-- Sizes and multiplication plan are chosen independently of the
    coefficient type. The realization uses concrete packet encoders,
    decoders, digit scans, and a scatter of the correction terms. -/
theorem thin_work {v : Nat} (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) :
    ∃ P : Plan a b v, P.products*v ≤ a*b*(v+15) ∧
      ∀ {K : Type u} [CommRing K], ∃ F : Fast K P,
        F.Valid ∧ F.work ≤ 100000000000 * a*b ∧ F.eval = P.eval := by
  by_cases small : v < 4
  · refine ⟨.direct,?_,?_⟩
    · rw [Plan.products,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
      omega
    · intro K _
      refine ⟨.direct,True.intro,?_,rfl⟩
      rw [Fast.work]
      have := Nat.mul_le_mul_left (a*b) (Nat.le_of_lt small)
      rw [Nat.mul_assoc 100000000000]
      omega
  have base : 2 ≤ v.log2 := Nat.le_of_not_lt (fun h =>
    small ((Nat.log2_lt (Nat.ne_of_gt hv)).mp h))
  let m := v.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have room : v ≤ 2^m := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨B,r⟩ := ready_batch (p := p) (s := s) (Q := Q) (d := d) (t := t)
    rfl hv (Nat.succ_pos _) room rfl rfl rfl rfl
  have fit : Q*s*v ≤ v^262144 := batch_fit (n := v) (p := p) (m := m) (d := d) (t := t)
    rfl base rfl rfl rfl rfl rfl
  have sub : s*v ≤ Q*s*v := by
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (s*v) B.pq
  have left := Nat.le_trans fit ha
  have right := Nat.le_trans sub (Nat.le_trans fit hb)
  refine ⟨.tiled B,tiled_bound B left right r.budget,?_⟩
  intro K _
  obtain ⟨P,ok⟩ := r.codes (K := K)
  have valid : (Fast.tiled B P : Fast K (Plan.tiled B : Plan a b v)).Valid := ⟨r,ok⟩
  exact ⟨.tiled B P, valid, fast_tiled_work B P r ok
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) left)
      (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) right), Fast.eval_eq _ valid⟩

end ThinMatmul.Panel
