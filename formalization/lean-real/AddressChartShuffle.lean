import AddressChartCore

/-! Local reordering by the actual recursive insertion algorithm.
Every step erases one occurrence and processes only the shorter tail. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
namespace ThinMatmul.LiveChart.Cost
open PackedBranch (Job Dots Shapes Plan)
open LiveCap (Site Marked Stamp)
open LiveCap.Inventory
open BlockVariance (Tuple Move)
open ReaderResidue (Digits)
open Adaptive (cfg)
open Cascade.Compile (Poly)
variable {n d s N I m : ℕ} {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V} {z : Adaptive}
    {es : List Stamp} {X Y Z W : Type}

open private eqMove from MoveOrder
attribute [local instance] eqMove
variable {l r : List Move}

/-- Count the first-occurrence search and adjacent swaps. One scan
of the residual list is enough for an erase and for moving one head. -/
def insertFee (a : Move) : List Move → ℕ
  | [] => 1
  | b::r => if b = a then 4 else 8 + insertFee a r

theorem insert_le (a : Move) (r : List Move) : insertFee a r ≤ 8*(r.length+1) := by
  induction r with
  | nil => simp [insertFee]
  | cons b r ih =>
    rw [insertFee,List.length_cons]
    split <;> omega

def permute : (l r : List Move) → l.Perm r → (Tuple l ≃ Tuple r) × ℕ
  | [],r,h => ((Shuffle.make [] r h).read,1)
  | a::l,r,h =>
    let ha := h.subset List.mem_cons_self
    let hr : l.Perm (r.erase a) := by simpa using h.erase a
    let v := permute l (r.erase a) hr
    let g := (Equiv.refl a.Slot).prodCongr v.1
    (g.trans (Shuffle.insert a r ha).read,
      v.2 + 2*(r.length+1) + insertFee a r + 4)

theorem permute_ok (h : l.Perm r) :
    (permute l r h).1 = (Shuffle.make l r h).read ∧
    (permute l r h).2 ≤ (l.length+1)*(16*(r.length+1)) := by
  induction l generalizing r with
  | nil => exact ⟨rfl,by rw [permute];simp;omega⟩
  | cons a l ih =>
    have hr : l.Perm (r.erase a) := by simpa using h.erase a
    obtain ⟨eq,cap⟩ := ih hr
    rw [permute]
    dsimp only
    constructor
    · rw [eq,Shuffle.make]
      rfl
    · have few : (r.erase a).length ≤ r.length := (List.erase_sublist ..).length_le
      have f : (l.length+1)*(16*((r.erase a).length+1)) ≤
          (l.length+1)*(16*(r.length+1)) := by gcongr
      have step := insert_le a r
      rw [List.length_cons,Nat.succ_mul (l.length+1)]
      omega

def rearrange (h : l.Perm r) : Program (Shuffle.make l r h).read :=
  let v := permute l r h
  ⟨v.1,v.2,(permute_ok h).1⟩

theorem rearrange_le (h : l.Perm r) :
    (rearrange h).fee ≤ (r.length+1)*(16*(r.length+1)) := by
  apply (permute_ok h).2.trans
  rw [h.length_eq]

end ThinMatmul.LiveChart.Cost
