import ThinMatmul.PackedBranchGrade
import ThinMatmul.ReaderResidueEntries

/-!
# Fine residues in the two parallel matrices

All statements refer to the same polynomial coefficients as in the
tensor proof. The ordinary reader matrix preserves the residue and
the exchanged matrix reverses it. This includes the parallel lift
and the projected ordinary inverse.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PolynomialSplit
open ThinMatmul.ReaderSwap (p a1)
open ThinMatmul.ReaderResidue (pos sample samples label label_pos pos_label samples_U)
universe u
variable {K : Type u} [CommRing K] {h n L a b c m u₀ : Nat}

theorem misses (hh : 0 < h) (r : Fin h) (i : Nat) (ne : r ≠ label hh i)
    (j : Nat) : i ≠ pos r j := by
  intro e
  apply ne
  rw [e,pos_label hh (Nat.dvd_refl h)]
  exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm

theorem ordinary_zero (hh : 0 < h) (r : Fin h) (x : Address u₀ m)
    (ne : r ≠ label hh x.2.2) (i : Fin u₀) :
    samples r (ordinary h (oneRow (K:=K) x) i) = 0 := by
  have e : samples r (oneRow (K:=K) x i) = 0 := by
    funext j k
    simp [samples,sample,oneRow,misses hh r x.2.2 ne]
  rw [ordinary,samples_U,e]
  have z := BinarySplit.U_add 1 (0 : Rows K (m+1)) 0
  rw [AddCommMonoid.add_zero] at z
  exact (AddCommGroup.add_left_inj _).mp (z.symm.trans (AddCommMonoid.zero_add _).symm)

theorem send_zero (hh : 0 < h) (x : Address (n+1) (p false n))
    (i : Fin (n+1)) (j : Fin (p false n)) (k : Nat)
    (ne : (label hh k).rev ≠ label hh x.2.2) :
    send false hh (onePoly (K:=K) x) i j k = 0 := by
  have e : request (n:=n) false (onePoly (K:=K) x) (label hh k) = 0 := by
    funext z
    simp [request,onePoly,sample,misses hh _ _ ne]
  simp only [send,weave,localLift,e,ReaderSwap.coeff,ReaderSwap.row,ReaderSwap.directions,
    ReaderSwap.read]
  simp [zero_at]
  grind

theorem zero_sample (hh : 0 < h) (r : Fin h) (x : Cell u₀ m L) (i : Fin u₀)
    (ne : r ≠ label hh x.2.2.val) : samples r (unit (K:=K) x i) = 0 := by
  funext j k
  simp [samples,sample,unit,misses hh _ _ ne]

theorem decode_zero (hn : 0 < n) (hh : 0 < h) (x : Cell (n+1) (p true n) L)
    (i : Fin (n+1)) (j : Fin (p true n+1)) (k : Nat)
    (ne : label hh k ≠ label hh x.2.2.val) :
    decode hn hh (s:=true) (unit (K:=K) x) i j k = 0 := by
  have e : gather true (label hh k) (unit (K:=K) x) =
      gather true (label hh k) 0 := by
    funext z t
    exact congrFun (congrFun (zero_sample hh _ x z.1 ne) z.2) t.val
  have v := decode_add hn hh (s:=true) (K:=K) 0 0
  rw [AddCommMonoid.add_zero] at v
  have z : decode hn hh (s:=true) (0 : RowsAt K (n+1) (p true n)) = 0 :=
    (AddCommGroup.add_left_inj _).mp (v.symm.trans (AddCommMonoid.zero_add _).symm)
  refine Eq.trans ?_ (congrFun (congrFun (congrFun z i) j) k)
  simp only [decode,weave,e]

theorem read_zero (r b c : Nat) : read r b c (0 : Rows K m) = 0 := by
  have v := blend_read (r:=r) (b:=b) (c:=c) 1 (0 : Rows K m) 0
  have z : blendRows (1 : K) (0 : Rows K m) 0 = 0 := by
    funext i j
    change (0:K) + 1 * 0 = 0
    grind
  rw [z] at v
  funext i
  have h := congrFun v i
  simp only [blend,Semiring.one_mul] at h
  change _ = (0:K)
  grind

theorem exchange_zero (hh : 0 < h) (x : Cell u₀ m L) (i : Fin u₀) (k : Nat)
    (ne : (label hh k).rev ≠ label hh x.2.2.val) :
    exchange h (b*h) (c*h) (unit (K:=K) x) i k = 0 := by
  have e := read_residue (b:=b) (c:=c) (label hh k) (unit (K:=K) x i)
  rw [zero_sample hh _ _ _ ne,read_zero] at e
  have y := congrFun e (k/h)
  simp only [sample,label_pos] at y
  exact y

end ThinMatmul.PackedBranch.Parallel
