import MeshLayout

/-! Actual address matching counts. Recover the cost of each inverse
address scan, every exchange unranking, the terminal stable permutation,
and the storage cells of every branch, even if no history later reads
that branch. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5400
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Matching
open Scale PackedBranch PackedHistory LiveCap.Computed
open ThinMatmul.Aspect.Splits.Mesh
open Cascade.Compile (sum_bounded)
variable {n s S t u H : ℕ} {j : Job} {V : Dots} {F G : Shapes s}
variable (a : Layout s j)

def invTest (i : Fin s) :=
  let xs := pairList j.batch.s a.t
  let pick := first a.split.pos i xs.entries
    (List.mem_map.mpr ⟨a.split.read i,xs.covers _,a.split.at_read i⟩)
  (pick.chosen,pick.tests)

theorem inv_eq (i : Fin s) :
    (invTest a i).1 = a.split.read i ∧ (invTest a i).2 ≤ s := by
  let xs := pairList j.batch.s a.t
  let pick := first a.split.pos i xs.entries
    (List.mem_map.mpr ⟨a.split.read i,xs.covers _,a.split.at_read i⟩)
  refine ⟨(a.split.at_pos pick.chosen).symm.trans (congrArg _ pick.exact),pick.count.trans_eq ?_⟩
  simp [xs,pairList,Schedule.either,Schedule.fin,Storage.width a.split]

def inverse := ((List.finRange s).map fun i => (invTest a i).2).sum

theorem inverse_le : inverse a ≤ s*s := by
  unfold inverse
  exact (Storage.ceiling _ s (fun i => (inv_eq a i).2) _).trans_eq (by rw [List.length_finRange])

include a in
theorem width : j.batch.s ≤ s := Nat.le.intro (Storage.width a.split)

def rankPrice (b : PackedHistory.Batch) := Unrank.tariff (Unrank.rise b.s b.k)

theorem rank_cap (b : PackedHistory.Batch) (h : b.s ≤ s) :
    rankPrice b ≤ (16*s+6)*(2*s+1)^2 := by
  obtain ⟨e,w⟩ := Unrank.rise_cost _ _ b.fit
  unfold rankPrice Unrank.tariff
  rw [e]
  have fit := b.fit
  refine Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.succ_le_succ ?_) 2)
  by_cases z : (Unrank.rise b.s b.k).peak = 0
  · rw [z]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (w.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))))

def stage :=
  rankPrice j.batch + 2*Unrank.tariff (Unrank.decode a.active (Splits.Mesh.zero j.batch)) +
    inverse a + 16*(s+1)^4

def leaf (i : Rank j.batch) :=
  Unrank.tariff (Unrank.decode a.active i) + (branch a (base a) rfl i).tests + 16*(s+1)^4

def fan :=
  let r := (Unrank.rise j.batch.s j.batch.k).value
  let e : r = j.batch.M := Unrank.rise_eq ..
  ((List.finRange r).map fun i => leaf a (Fin.cast e i)).sum

theorem stage_le : stage a ≤ 4*sweep s := by
  have rising := rank_cap _ (width a)
  have root := (branch_cost a (base a) rfl (Splits.Mesh.zero j.batch)).2
  have scan := inverse_le a
  unfold stage sweep
  omega

theorem fan_le : fan a ≤ j.batch.M *
    ((16*s+6)*(2*s+1)^2 + s*s + 16*(s+1)^4) := by
  unfold fan
  dsimp only
  refine le_trans (Storage.ceiling _ _ ?_ _) (Nat.mul_le_mul_right _ ?_)
  · intro i
    unfold leaf
    exact Nat.add_le_add_right (Nat.add_le_add (branch_cost a (base a) rfl _).2
      (branch_cost a (base a) rfl _).1) _
  · rw [List.length_finRange,Unrank.rise_eq]; exact le_rfl

def price : {js : List Job} → {F G : Shapes s} → Plan s js F G → ℕ
  | _,_,_,.done .. => 0
  | _,_,_,.fork a _ => stage a + fan a
  | _,_,_,.sort a _ => stage a + fan a

theorem single_price : price (single a (base a) rfl).val = stage a + fan a := rfl

theorem payment (hs : s≤S) (p : Plan s [j] F G) :
    price p + Storage.slots p ≤ per S j.batch := by
  have alloc : Storage.slots p ≤ (3*s+2)*2*j.batch.M := by
    have e := Storage.slots_le p
    simpa [SingleRun.ranks] using e
  have fill : (3*s+2)*2 ≤ 48*(s+1)^4 := by
    have w := Nat.le_self_pow (by decide : 4≠0) (s+1)
    omega
  have sub : price p ≤ 4*sweep s + j.batch.M *
      ((16*s+6)*(2*s+1)^2 + s*s + 16*(s+1)^4) := by
    cases p with
    | fork a _ => exact Nat.add_le_add (stage_le a) (fan_le a)
    | sort a _ => exact Nat.add_le_add (stage_le a) (fan_le a)
  unfold per
  rw [extent_eq,Nat.add_mul]
  refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left _ (mono hs))
    (Nat.mul_le_mul_left _ (mono hs)))
  refine (Nat.add_le_add sub (alloc.trans (Nat.mul_le_mul_right _ fill))).trans_eq ?_
  unfold sweep
  ring

end ThinMatmul.Aspect.Mesh.Matching
