import ThinMatmul.PackedBranchWired

/-!
# Reading a nonzero matrix entry

The support description recovers the actual shared repetition and
the class basis entry. It distinguishes unchanged digits from the
allowed off-diagonal class transition.
-/
namespace ThinMatmul.PackedBranch.Parallel
open Lean.Grind ThinMatmul.MultiTensor
open ThinMatmul.ReaderSwap
open ThinMatmul.ScanCircuit (sumOn)
universe u
variable {K : Type u} [CommRing K] {s q : Bool} {n v w L : Nat}

theorem back_pick (W : Copy s n → K) (y : Copy s n) :
    sumOn (allCopies s n) (fun t => W t * delta t y) = W y := by
  refine Eq.trans ?_ (pick _ (all_nodup s n) y (all_mem _) W)
  apply congr_sum
  intro t _
  have h : (delta t y : K) = delta y t := by simp [delta,eq_comm]
  rw [h,CommSemiring.mul_comm]

theorem output_apply (hn : 0 < n) (W : Copy true n → K) (y : Copy true n) :
    sumOn (allCopies true n) (fun t => W t * classOutput hn (delta t) y) =
      classOutput hn W y := by
  by_cases hit : ∃ i, pivot (second:=true) hn i = y
  · obtain ⟨i,rfl⟩ := hit
    have tr (X : Copy true n → K) :
        transport (ReaderSwap.low hn) (pivot (second:=true) hn) X (pivot hn i) =
          X (ReaderSwap.low hn i) :=
      transport_at (ReaderSwap.low hn) (pivot (second:=true) hn)
        (fun _ _ => pivot_inj hn) X i
    simp only [classOutput,tr]
    rw [← back_pick W (pivot hn i),← back_pick W (ReaderSwap.low hn i)]
    refine Eq.trans ?_ (Panel.total_sub (allCopies true n)
      (fun t => W t * delta t (pivot hn i)) (fun t => W t * delta t (ReaderSwap.low hn i)))
    apply congr_sum
    intro _ _
    grind
  · have tr (X : Copy true n → K) :
        transport (ReaderSwap.low hn) (pivot (second:=true) hn) X y = 0 :=
      transport_off _ _ _ _ (fun i e => hit ⟨i,e⟩)
    simp only [classOutput,tr]
    refine Eq.trans ?_ ((back_pick W y).trans ?_)
    · apply congr_sum
      intro _ _
      grind
    · grind

theorem column_ne (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (F : Copy s n → Copy s n → K) (W : Cell (n+1) (p s n) L → K)
    (j : Fin v) (k : Fin L) (z : Digit s n × Fin w)
    (nz : column hn ready crop F W j k z ≠ 0) :
    ∃ i : Fin v, z.2 = Fin.castLE crop i ∧
      j = (ReaderSwap.route hn ready (z.1,i)).2 ∧
      sumOn (allCopies s n) (fun t => W (t.1,t.2,k) *
        F t (coordinate hn (ReaderSwap.route hn ready (z.1,i)).1)) ≠ 0 := by
  have h : z.2.val < v := Nat.lt_of_not_ge (fun out =>
    nz (column_tail hn ready crop F W j k z out))
  let i : Fin v := ⟨_,h⟩
  let y := ReaderSwap.route hn ready (z.1,i)
  refine ⟨i,rfl,?_⟩
  have e : unrouted hn ready crop (coordinate hn y.1,y.2) = z :=
    unrouted_eq hn ready crop (z.1,i)
  have hcol := column_at hn ready crop F W j k (coordinate hn y.1,y.2)
  rw [e] at hcol
  rw [hcol] at nz
  constructor
  · by_cases eq : j = y.2
    · exact eq
    · exact (nz (by simp [delta,eq,Semiring.mul_zero])).elim
  · intro zero
    exact nz (by rw [zero,Semiring.zero_mul])

def Edge (s q : Bool) (z : Digit s n × Fin w) (x : Mark s q n v) :=
  z.2.val < v ∧ ((⟨q,x.1⟩ : Digit s n) = z.1 ∨ grade s q = grade s z.1.fst + 1)

theorem edge_of_route (hn : 0 < n) (ready : Ready s n v) (crop : v ≤ w)
    (z : Digit s n × Fin w) (x : Mark s q n v) (i : Fin v) (ok : z.2 = Fin.castLE crop i)
    (rep : (sendBack ready q x).2.2 = (ReaderSwap.route hn ready (z.1,i)).2)
    (law : allowed s z.1.fst q) : Edge s q z x := by
  have h := route_grade hn ready (z.1,i) q
    (Copies.combine (sendBack ready q x).1 (sendBack ready q x).2.1) law
  have e : emit hn ready q (ReaderSwap.route hn ready (z.1,i)).2
      (Copies.combine (sendBack ready q x).1 (sendBack ready q x).2.1) =
      ((⟨q,x.1⟩ : Digit s n),x.2) := by
    rw [← rep]
    exact congrArg (fun z => ((⟨q,z.1⟩ : Digit s n),z.2)) (receive_send hn ready q x)
  refine ⟨by rw [ok]; exact i.isLt,?_⟩
  dsimp only at h
  rw [e] at h
  exact h.imp And.left id

end ThinMatmul.PackedBranch.Parallel
