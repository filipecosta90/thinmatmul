import ThinMatmul.PanelWork

namespace ThinMatmul.Panel
open DisjointRecovery
variable {D : Type} {p n Q s m t d : Nat}

def maskCode (m : Nat) (pos : 0 < m) {t : Nat} (size : t = 16*m) :
    {ss : List (Mask t) // ss.length = 2^m ∧ ss.Nodup ∧ Separated ss} := by
  have esize : t = 8*m + 8*m := by omega
  clear size
  subst t
  let l := greedy (2^m) (binary (8*m))
  have len : l.length = 2^m := by
    apply greedy_length _ _ (List.Sublist.refl _)
    rw [binary_length, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have far : l.Pairwise (fun x y => 8*m ≤ 4*dist x y) := greedy_far _ _
  exact ⟨l.map paired, by rw [List.length_map,len],
    paired_nodup (by omega) l far, paired_sep (by omega) l far⟩

def layoutCode [DecidableEq D] (alpha : Schedule D) (p : alpha.size = 2^32)
    (pos : 0 < t) (size : d = 512*t) :
    {C : Word t D → Mask d // (∀ j, 2 * card (C j) = d) ∧
      ∀ j h, h ≠ j → d ≤ 8 * card (diff (C j) (C h))} := by
  obtain ⟨ss,len,distinct,sep⟩ := maskCode (32*t) (by omega) (t := d) (by omega)
  have same : ss.length = (indices alpha t).length := by
    rw [indices_size,p,len,Nat.pow_mul]
  let C := assign (indices alpha t) (indices_cover alpha) ss same
  have mem : ∀ i, C i ∈ ss := assign_mem _ _ _ _
  refine ⟨C,fun i => sep.2.1 _ (mem i), ?_⟩
  intro j h ne
  apply sep.2.2 _ (mem j) _ (mem h)
  intro e
  exact ne (assign_inj _ _ _ _ distinct _ _ e).symm

def readyCode (pval : p = 2^32) (pos : 0 < n) (mp : 0 < m) (room : n ≤ 2^m)
    (width : t = 16*m) (size : d = 512*t)
    (many : Q = p^t) (side : s = p^(d/2)) :
    {B : Batch Q s n // B.Ready} := by
  let alpha := Schedule.fin p
  have np : 0 < p := by rw [pval]; decide
  have hd : alpha.entries.Nodup := List.nodup_finRange _
  have ap : alpha.size = p := Schedule.size_fin _
  have pq : 0 < Q := by rw [many]; exact Nat.pow_pos np
  have ps : 0 < s := by rw [side]; exact Nat.pow_pos np
  have large : 16^8 ≤ alpha.size := by rw [ap,pval]; decide
  have room' : n ≤ 2^t := Nat.le_trans room (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨ss,len,distinct,sep⟩ := maskCode m mp width
  obtain ⟨C,half,far⟩ := layoutCode alpha (ap.trans pval) (t := t) (by omega) size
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

end ThinMatmul.Panel
