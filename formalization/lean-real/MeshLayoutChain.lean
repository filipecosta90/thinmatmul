import MeshLayoutActual
import MeshDecode

/-! Add the measured allocations and matching counts over all groups
of an actual three-pass itinerary. Only singleton jobs are charged
separately: this is where the earlier return of the digits matters. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 5400
namespace ThinMatmul.Aspect.Mesh.Matching
open Scale PackedBranch LiveCap.Computed
open Splits
variable {n d s t H C A : ℕ} {V : Dots} {F G : Shapes s} {bs : List (List Job)}
  {ts : List Loan} {z : Size} {π : MultiState.Leg → ℝ}
attribute [local csimp] Storage.returned_compiled

def clean (ts : List Loan) := ∀ a ∈ ts, ∀ b ∈ a.blocks, b.length=1

def localCost : {bs : List (List Job)} → {V : Dots} → {F G : Shapes s} →
    Group s H bs V F G → ℕ
  | _,_,_,_,.done => 0
  | _,_,_,_,.step p _ _ tail => price p + Storage.slots p + localCost tail

def paid : {ts : List Loan} → {F G : Shapes s} → Route s n ts F G → ℕ
  | _,_,_,.done => 0
  | _,_,_,.step _ _ g tail => sweep s + localCost g + paid tail

theorem local_le (h : s≤t) (g : Group s H bs V F G) (one : ∀ b ∈ bs, b.length=1) :
    localCost g ≤ ((batches bs).map (per t)).sum := by
  induction g with
  | done => exact Nat.zero_le _
  | @step l bs V F G X p _ _ tail ih =>
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (one _ List.mem_cons_self)
    exact Nat.add_le_add (payment h p) (ih fun b hb => one b (List.mem_cons_of_mem _ hb))

theorem paid_le (p : Route s n ts F G) (h : clean ts) :
    paid p ≤ sum s (Loan.trace ts) := by
  induction p with
  | done => exact Nat.zero_le _
  | @step a b bs F G X ts W δ E g tail ih =>
    have ht : a≤s := Nat.le.intro (Storage.width δ)
    exact Nat.add_le_add (Nat.add_le_add_left (local_le ht g (h _ List.mem_cons_self)) _)
      (ih fun t v => h t (List.mem_cons_of_mem _ v))

theorem included (u : Itinerary z C A n d) (hn : 513≤n) (hd : ShortListScale.Φ n≤d)
    (h : clean u.ts) :
    paid u.route * (n+2*d+16)^2 ≤ layoutFee u hn hd :=
  Nat.mul_le_mul_right _ (paid_le u.route h)

theorem aligned {T : Table s n} (h : Aligneds T d π ts) : clean ts := by
  unfold Aligneds at h
  generalize (SingleRun.mesh n).reverse = l at h
  induction h with
  | nil => simp [clean]
  | @cons x y xs ys hy hs ih =>
    intro a ha b hb
    rcases List.mem_cons.mp ha with rfl|ha
    · obtain ⟨_,j,_,_,rfl⟩ := hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      rfl
    exact ih a ha b hb

theorem join {us vs : List Loan} (h : clean us) (k : clean vs) : clean (us++vs) :=
  fun a ha => (List.mem_append.mp ha).elim (h a) (k a)

theorem aligned_three {a b c : ℕ} {T : Table a n} {U : Table b n} {V : Table c n}
    {us vs : List Loan} (h : Aligneds T d π ts) (k : Aligneds U d π us)
    (l : Aligneds V d π vs) : clean (ts++us++vs) :=
  join (join (aligned h) (aligned k)) (aligned l)

end ThinMatmul.Aspect.Mesh.Matching
