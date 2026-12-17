import ClockCount
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

namespace Storage
open PackedFourier (Chain Ticket trace)
open SingleRun (ranks issued ready)
variable {ts : List Ticket} {bs : List (List Job)} {V : PackedBranch.Dots} {H : ℕ}

theorem returned_compiled : PackedBranch.returned = returnedDims :=
  funext fun j => funext fun m => funext fun x => (dims_eq j m x).symm

attribute [local csimp] returned_compiled

/-- Perform the materialization once for each actual block. -/
def writeGroup : {bs : List (List Job)} → {V : PackedBranch.Dots} → {F G : Shapes s} →
    (g : Group s H bs V F G) → {g' : Group s H bs V F G // g' = g}
  | _,_,_,_,.done => ⟨.done,rfl⟩
  | _,_,_,_,.step P x ok tail =>
    let q := write P
    let v := writeGroup tail
    ⟨.step q.val x ok v.val, by rw [q.property,v.property]⟩

def writeChain : {ts : List Ticket} → {F G : Shapes s} →
    (p : Chain s n ts F G) → {p' : Chain s n ts F G // p' = p}
  | _,_,_,.done => ⟨.done,rfl⟩
  | _,_,_,.step π E g tail =>
    let v := writeGroup g
    let p := writeChain tail
    ⟨.step π E v.val p.val, by rw [v.property,p.property]⟩

def groupSlots : {bs : List (List Job)} → {V : PackedBranch.Dots} → {F G : Shapes s} →
    Group s H bs V F G → ℕ
  | _,_,_,_,.done => 0
  | _,_,_,_,.step P _ _ tail => slots P + groupSlots tail

def chainSlots : {ts : List Ticket} → {F G : Shapes s} → Chain s n ts F G → ℕ
  | _,_,_,.done => 0
  | _,_,_,.step _ _ g tail => groupSlots g + chainSlots tail

theorem groupSlots_le (g : Group s H bs V F G) :
    groupSlots g ≤ (3*s+2)*((batches bs).length + bs.length)*ranks (batches bs) := by
  induction g with
  | done => simp [groupSlots,batches]
  | @step l bs V F G J P x ok tail ih =>
    have h : batches (l::bs) = l.map Job.batch ++ batches bs := by simp [batches]
    have prod : ranks (batches (l::bs)) = ranks (l.map Job.batch) * ranks (batches bs) := by
      simp [h,ranks]
    have h₁ := Nat.le_mul_of_pos_right (ranks (l.map Job.batch)) (ranks_pos (batches bs))
    have h₂ := Nat.le_mul_of_pos_left (ranks (batches bs)) (ranks_pos (l.map Job.batch))
    rw [groupSlots,prod,h,List.length_append,List.length_map,List.length_cons]
    apply (Nat.add_le_add ((slots_le P).trans (Nat.mul_le_mul_left _ h₁))
      (ih.trans (Nat.mul_le_mul_left _ h₂))).trans
    exact le_of_eq (by ring)

def units (t : Ticket) := (batches t.blocks).length + t.blocks.length

theorem chainSlots_le {I : ℕ} (p : Chain s n ts F G) (h : ready n I (trace ts)) :
    chainSlots p ≤ (3*s+2)*(ts.map units).sum * I := by
  induction p generalizing I with
  | done => simp [chainSlots]
  | @step a b bs F G ts W π E g tail ih =>
    have ha : a ≤ s := Nat.le.intro (width π)
    let l := batches bs
    change SingleRun.price n l ≤ I ∧ ready n (issued n I l) (trace ts) at h
    have le := SingleRun.ranks_le_price n l
    have few := Nat.mul_le_mul_right (I / SingleRun.price n l) le
    have next : issued n I l ≤ I := few.trans (Nat.mul_div_le I _)
    have top := (groupSlots_le g).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (show 3*a+2 ≤ 3*s+2 by omega)) (le.trans h.1))
    have end₀ := (ih h.2).trans (Nat.mul_le_mul_left _ next)
    rw [chainSlots,List.map_cons,List.sum_cons,units]
    apply (Nat.add_le_add top end₀).trans
    exact le_of_eq (by dsimp; ring)

end Storage
end ThinMatmul.LiveCap.Computed
