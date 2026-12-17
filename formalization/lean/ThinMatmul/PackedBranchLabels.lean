import ThinMatmul.PackedBranchResidues

/-!
# A residue and digit certificate on the actual routed reader

Every nonzero entry of the restriction matrices carries both
certificates. The assertions use the incoming index before rounding
and apply at every divisor of the stride.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap (p a1 Digit rounded ready_rounded round_loss)
open ThinMatmul.ReaderResidue (label sample samples label_pos fixed reversed childLabel)
universe u
variable {K : Type u} [CommRing K] {h n w a b c d v L : Nat} {s : Bool}

def branchLabel (d : Nat) (q : Bool) := childLabel d (if q then 3 else 0)

theorem first_polynomial (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (hd : 0 < d) (div : d ∣ h) (q : Bool) (x : Address (n+1) (p false n))
    (i : Cell (n+1) (p false n) (n*h+h))
    (nz : value ((firstMove K hn hh size).put q x) i ≠ 0) :
    (branchLabel d q).run (label hd i.2.2.val) = label hd x.2.2 := by
  cases q with
  | false =>
    apply fixed hd hh div
    apply Classical.byContradiction
    intro ne
    have e := congrFun (congrFun (ordinary_zero (K:=K) hh _ x ne i.1) i.2.1) (i.2.2.val/h)
    simp only [samples,sample,label_pos] at e
    exact nz e
  | true =>
    apply reversed hd hh div
    apply Classical.byContradiction
    intro ne
    rw [first_put] at nz
    exact nz (send_zero hh x i.1 i.2.1 _ ne)

theorem second_polynomial (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (hd : 0 < d) (div : d ∣ h) (q : Bool) (x : Address (n+1) (p true n))
    (i : Cell (n+1) (p true n) (b+h+a))
    (nz : (secondMove K hn hh size).get q x (unit i) ≠ 0) :
    (branchLabel d q).run (label hd i.2.2.val) = label hd x.2.2 := by
  cases q with
  | false =>
    apply fixed hd hh div
    rw [second_get] at nz
    exact Eq.symm (Classical.byContradiction (fun ne => nz (decode_zero hn hh i _ _ _ ne)))
  | true =>
    apply reversed hd hh div
    change exchange h (b+a) (a1 true n*h) (unit (K:=K) i) x.1 x.2.2 ≠ 0 at nz
    rw [size] at nz
    have hit : (label hh x.2.2).rev = label hh i.2.2.val :=
      Classical.byContradiction (fun ne => nz (exchange_zero hh i _ _ ne))
    rw [← hit,Fin.rev_rev]

theorem column_some (hn : 0 < n) (ready : ReaderSwap.Ready s n v) (crop : v ≤ w)
    (F : ReaderSwap.Copy s n → ReaderSwap.Copy s n → K)
    (W : Cell (n+1) (p s n) L → K) (j : Fin v) (k : Fin L) (z : Digit s n × Fin w)
    (nz : column hn ready crop F W j k z ≠ 0) :
    ∃ i : ReaderSwap.Copy s n, W (i.1,i.2,k) ≠ 0 := by
  obtain ⟨_,_,_,active⟩ := column_ne hn ready crop F W j k z nz
  apply Classical.byContradiction
  intro no
  apply active
  apply PackedRestriction.vanish
  intro i _
  have e : W (i.1,i.2,k) = 0 := Classical.byContradiction (fun ne => no ⟨i,ne⟩)
  rw [e,Semiring.zero_mul]

theorem first_reader (hn : 0 < n) (hh : 0 < h) (size : c+a = a1 false n*h)
    (hd : 0 < d) (div : d ∣ h) (q : Bool)
    (x : Fin (if q then c+a else n*h) × Mark false q n (rounded false n w))
    (k : Fin (n*h+h)) (z : Digit false n × Fin w)
    (nz : (((firstMove K hn hh size).routed hn w).step q).maps.right x (k,z) ≠ 0) :
    Edge false q z x.2 ∧ (branchLabel d q).run (label hd k.val) = label hd x.1.val := by
  refine ⟨first_edge hn hh size q x k z nz,?_⟩
  rw [Split.routed,Split.wired_right] at nz
  obtain ⟨i,hit⟩ := column_some hn (ready_rounded false n w) (round_loss hn false w).1 _ _ _ _ _ nz
  exact first_polynomial (K:=K) hn hh size hd div q (posted (ready_rounded false n w) q x).1
    (i.1,i.2,k) hit

theorem second_reader (hn : 0 < n) (hh : 0 < h) (size : b+a = n*h)
    (hd : 0 < d) (div : d ∣ h) (q : Bool)
    (x : Fin (if q then a1 true n*h else b+a) × Mark true q n (rounded true n w))
    (k : Fin (b+h+a)) (z : Digit true n × Fin w)
    (nz : (((secondMove K hn hh size).routed hn w).step q).maps.out x (k,z) ≠ 0) :
    Edge true q z x.2 ∧ (branchLabel d q).run (label hd k.val) = label hd x.1.val := by
  refine ⟨second_edge hn hh size q x k z nz,?_⟩
  rw [Split.routed,Split.wired_out] at nz
  obtain ⟨i,hit⟩ := column_some hn (ready_rounded true n w) (round_loss hn true w).1 _ _ _ _ _ nz
  exact second_polynomial (K:=K) hn hh size hd div q (posted (ready_rounded true n w) q x).1
    (i.1,i.2,k) hit

end ThinMatmul.PackedBranch.Parallel
