import GroupSizeBoundary

/-! Cut the actual ticket list at any group boundary. The lists on
both sides provide the restrictions required for the size comparison. -/
namespace ThinMatmul.GroupSize
open MultiState (Config)
open PackedBranch (Shapes)
open PackedFourier (Chain Ticket)
noncomputable section
variable {n s : ℕ} {F G : Shapes s}

theorem split (u v : List Ticket) (c : Chain s n (u ++ v) F G) :
    ∃ J, Nonempty (Chain s n u F J) ∧ Nonempty (Chain s n v J G) := by
  induction u generalizing F with
  | nil => exact ⟨_,⟨.done⟩,⟨c⟩⟩
  | cons t u ih =>
    rw [List.cons_append] at c
    cases c with
    | step π E g tail =>
      obtain ⟨J,⟨p⟩,q⟩ := ih tail
      exact ⟨J,⟨.step π E g p⟩,q⟩

theorem run_append (n I : ℕ) (u v : SingleRun.Lists) :
    SingleRun.run n I (u ++ v) = SingleRun.run n (SingleRun.run n I u) v := by
  induction u generalizing I with
  | nil => rfl
  | cons l u ih => exact ih _

end
end ThinMatmul.GroupSize

namespace ThinMatmul.BudgetTransfer.Packed
open IntegralAlgebra (K Prepared activeCopies padded_group)
open IntegralAlgebra.Initial (radius reserve matrixRows)
open PackedBranch (Shapes config)
open MultiState (Config)
open PackedFourier (Ticket Chain trace roll roll_append)
open MultiTensor (Restriction)
open SmoothOrders (Reserved needed maxBits lengthAt)
open SingleRun (Three)
open SingleRun.Spare (reserved)
open RunLoans (final)
open GroupSize (xs ys zs Regular Positive run_append)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {m n d p L : ℕ} {a : Three n d μ}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (choice : PackedBranch.Group.Reader (K R.1))

def afterPrefix (L n : ℕ) (u : List Ticket) (F : Shapes (2*d)) : Config (2*d) :=
  config (SingleRun.run n (SingleRun.Spare.start L n d) (trace u))
    (roll n (RunLoans.initial L d) u) F

def tickets := b.path.ts ++ b.path.us ++ b.path.vs

variable {u v : List Ticket} {F : Shapes (2*d)}
  (eq : u ++ v = b.tickets) (pre : Chain (2*d) n u b.roots F) (post : Chain (2*d) n v F b.path.G)

include eq in
theorem split_trace : trace u ++ trace v = a.lists := by
  have h := b.path.built.agrees
  change trace b.tickets = _ at h
  rw [← eq,trace,List.map_append] at h
  exact h

include eq in
include choice pre in
theorem prefix_fit :
    Nonempty (Restriction ((Prepared.startConfig L n b.roots).tensor (K R.1))
      ((afterPrefix L n u F).tensor (K R.1))) := by
  have hn := b.path.built.hn
  have include' : ∀ l ∈ trace u, l ∈ a.lists := by
    rw [← b.split_trace eq]
    exact fun _ h => List.mem_append_left _ h
  exact ⟨pre.play (by omega)
    (fun l h => (a.each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu
      (include' l h)).1)
    (fun l h => padded_group R l (include' l h)) _ _ choice⟩

include eq in
include choice post in
theorem suffix_fit :
    Nonempty (Restriction ((afterPrefix L n u F).tensor (K R.1)) (finalTensor (L:=L) R)) := by
  have hn := b.path.built.hn
  have include' : ∀ l ∈ trace v, l ∈ a.lists := by
    rw [← b.split_trace eq]
    exact fun _ h => List.mem_append_right _ h
  let P := post.play (by omega)
    (fun l h => (a.each (by omega) b.path.built.hm b.path.built.hd b.path.built.hu
      (include' l h)).1)
    (fun l h => padded_group R l (include' l h))
    (SingleRun.run n (SingleRun.Spare.start L n d) (trace u))
    (roll n (RunLoans.initial L d) u) choice
  have balance := Prepared.balance b.paid b.path.matchJobs
  have tail := b.path.built.crop R (SingleRun.Spare.start L n d) (RunLoans.initial L d)
    (le_refl (activeCopies L a)) (balance 1) (balance 2) (balance 0)
  have e : b.path.ts ++ b.path.us ++ b.path.vs = u ++ v := eq.symm
  rw [e,trace,List.map_append,run_append,roll_append] at tail
  exact ⟨P.thenDo tail⟩

include eq pre post in
theorem chain_boundary :
    let D := afterPrefix L n u F
    Regular D.factors ∧ Positive D ∧
    (radius n+1)^(reserve n d) * (xs D).length ≤ (matrixRows L n d).size ∧
    reserved n d * (ys D).length ≤ (b.formula R choice).terms ∧
    reserved n d * (zs D).length ≤ (b.formula R choice).terms := by
  have reg := b.regular.chain pre
  obtain ⟨p⟩ := b.prefix_fit R choice eq pre
  obtain ⟨q⟩ := b.suffix_fit R choice eq post
  exact ⟨reg,b.suffix_positive R _ q,b.boundary R choice _ reg p q⟩

theorem every_boundary (u v : List Ticket) (eq : u ++ v = b.tickets) :
    ∃ F : Shapes (2*d), Nonempty (Chain (2*d) n u b.roots F) ∧
      Nonempty (Chain (2*d) n v F b.path.G) ∧
      let D := afterPrefix L n u F
      Regular D.factors ∧ Positive D ∧
      (radius n+1)^(reserve n d) * (xs D).length ≤ (matrixRows L n d).size ∧
      reserved n d * (ys D).length ≤ (b.formula R choice).terms ∧
      reserved n d * (zs D).length ≤ (b.formula R choice).terms := by
  have path : Chain (2*d) n (u ++ v) b.roots b.path.G := by
    rw [eq]
    exact b.path.built.path
  obtain ⟨J,⟨left⟩,⟨right⟩⟩ := GroupSize.split u v path
  exact ⟨J,⟨left⟩,⟨right⟩,b.chain_boundary R choice eq left right⟩

end
end ThinMatmul.BudgetTransfer.Packed
