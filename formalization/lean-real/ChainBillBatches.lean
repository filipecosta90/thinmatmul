import ChainBill

/-! A uniform bound on all local split positions in one ticket. -/
namespace ThinMatmul.BudgetTransfer.Packed
variable {μ : ℕ} {plain : Bool}
open PackedHistory (Batch)
open Population (ell)
open SingleRun (Three moves radix)
variable {n d L : ℕ} {a : Three n d μ} {l : List Batch}

theorem batch_sum (b : Packed L a plain) (hl : l ∈ a.lists) :
    1 + (l.map Batch.s).sum ≤ n^100 := by
  have P := b.path.built
  have hn := P.hn
  have h : 257 ≤ n := by omega
  have short : l.length ≤ n^6 := by
    have le : l.length ≤ moves a.lists := by
      unfold moves
      rw [List.length_flatten]
      exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hl)
    have cost := (SingleRun.three_counts a h P.hm P.hd P.hu).2.1
    refine le.trans ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans
      (cost.trans ?_))
    rw [show n^6 = n*n^5 by ring]
    exact Nat.mul_le_mul (by omega) P.hu
  have size : radix n ≤ n^80 := by
    have base : 2^ell n ≤ n^2 := by
      rw [ell,pow_succ,sq]
      exact Nat.mul_le_mul ((Nat.log2_self_le (show n-1 ≠ 0 by omega)).trans
        (Nat.sub_le _ _)) (by omega)
    rw [radix,Nat.mul_comm 40,pow_mul]
    exact (Nat.pow_le_pow_left base 40).trans_eq (by ring)
  have small := (a.each h P.hm P.hd P.hu hl).1
  have mass : (l.map Batch.s).sum ≤ n^86 := by
    have le := SingleRun.charge (f:=Batch.s) (p:=1) (q:=radix n)
      (l:=l) (fun i hi => by rw [mul_one]; exact small i hi)
    rw [mul_one] at le
    exact le.trans ((Nat.mul_le_mul short size).trans_eq (by ring))
  have pos := Nat.pow_pos (show 0 < n by omega) (n:=86)
  have grow : 2*n^86 ≤ n^100 := by
    rw [show n^100 = n^14*n^86 by ring]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ n by omega).trans (Nat.le_self_pow (by decide) _))
  omega

end ThinMatmul.BudgetTransfer.Packed
