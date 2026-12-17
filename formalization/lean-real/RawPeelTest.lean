import RawEncoderGraph
import RawRepairPick

/-! Fixed mask to repair schedule. The generator scans the materialized
rows and the list of unknown positions. The row numbers, sample indices
and membership tests use linear comparisons, without hashing. -/
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort.Repair.Peel
open PacketPeeling PacketRecovery RecursivePacket Sampler PacketExpansion
variable {I : Type} {M n b t k p d D w : ℕ}

def scan (n p : ℕ) := n*(p+16)+8
theorem scan_mono {n k : ℕ} (h : n ≤ k) (p : ℕ) : scan n p ≤ scan k p :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

def marked (f : I → Bool) (q : ∀ i, Address (f i) p) (l : List I) :
    Address (l.filter f) (scan l.length p) := by
  match l with
  | [] => exact ⟨([],8),rfl,by simp [scan]⟩
  | i::l =>
    let x := q i
    let y := marked f q l
    refine ⟨(if x.raw.1 then i::y.raw.1 else y.raw.1,x.raw.2+y.raw.2+16),?_,?_⟩
    · simp [x.hit,y.hit,List.filter_cons]
    · dsimp only
      have := x.fee
      have h := y.fee
      simp only [scan,List.length_cons,Nat.succ_mul] at h ⊢
      omega

def memPrice (M : ℕ) := scan (4*M) (stride M)
def lostPrice (M : ℕ) := memPrice M + lookupPrice M + 32

def member (i : Fin n) (s : List (Fin n)) (cap : n ≤ 4*M) (len : s.length ≤ 4*M) :
    Address (decide (i ∈ s)) (memPrice M) := by
  let f (j : Fin n) := decide (i = j)
  let q (j : Fin n) : Address (f j) (stride M) := by
    let e := equal i.val j.val
    exact ⟨e, Bool.eq_iff_iff.mpr (by simp [e,f,(equal_ok ..).1,Fin.val_inj]),
      (equal_ok ..).2.trans (by unfold stride;omega)⟩
  let v := marked f q s
  refine ⟨(!v.raw.1.isEmpty,v.raw.2),?_,v.fee.trans (scan_mono len _)⟩
  dsimp only
  rw [v.hit]
  apply Bool.eq_iff_iff.mpr
  simp [List.filter_eq_nil_iff,f]

def eraseIdx (s : List (Fin n)) (i : Fin n) (cap : n ≤ 4*M) (len : s.length ≤ 4*M) :
    Address (remove s i) (memPrice M) := by
  let f (j : Fin n) := decide (j ≠ i)
  let q (j : Fin n) : Address (f j) (stride M) := by
    let e := equal j.val i.val
    refine ⟨(!e.1,e.2+4),?_,?_⟩
    · apply Bool.eq_iff_iff.mpr
      simp [e,f,← Bool.not_eq_true,(equal_ok ..).1,Fin.val_inj]
    · have : e.2 ≤ 4*(j.val+1) := (equal_ok ..).2
      dsimp only;unfold stride;omega
  exact (marked f q s).relax (scan_mono len _)

def lostIdx (sample : ℕ → List (Fin (4*w))) (hs : ∀ i < d, (sample i).length = D)
    (good : ℕ → Bool) (data : Table sample d) (mask : Table good d)
    (hd : 0 < d) (hD : 0 < D) (dd : d ≤ M) (dd' : D ≤ M) (ww : w ≤ M)
    (i : Fin (4*w)) :
    Address (decide (i ∈ holes sample d good)) (lostPrice M) := by
  let v := seek sample hs good data mask i (symbols d D).entries dd dd' ww
  refine ⟨(v.raw.1.isNone,v.raw.2+4),?_,?_⟩
  · dsimp only
    apply Bool.eq_iff_iff.mpr
    rw [Option.isNone_iff_eq_none,decide_eq_true_eq,v.hit]
    constructor
    · intro h
      by_contra e
      have ok := Greedy.picked sample hs hd hD good i e
      exact List.find?_eq_none.mp h (Greedy.pickAt sample hs hd hD good i) ((symbols d D).covers _) (by
        simp [ok.1,ok.2])
    · intro h
      refine List.find?_eq_none.mpr ?_
      intro s _ hit
      simp only [Bool.and_eq_true] at hit
      have z := hit
      have k := (erased_iff sample good i).mp h s.1.val
        (List.mem_filter.mpr ⟨List.mem_range.mpr s.1.isLt,z.1⟩)
      exact k ((of_decide_eq_true z.2) ▸ List.getElem_mem (l:=sample s.1.val)
        (n:=s.2.val) (by rw [hs _ s.1.isLt];exact s.2.isLt))
  · have z : v.raw.2 ≤ findPrice M (M*M) := by
      apply v.fee.trans
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      change (symbols d D).size ≤ _
      rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
      exact Nat.mul_le_mul dd dd'
    dsimp only
    unfold lostPrice lookupPrice
    omega

end ThinMatmul.RawPort.Repair.Peel
