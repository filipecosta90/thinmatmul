import ThinMatmul.RunClockRoots

/-!
# Reading a ranked branch on the output clock

The frame prefix gives the absolute batch index, so its quotient by
four selects the shift. Advancing by one rank leaves the later class
choices unchanged, including those of policies that adapt to the rank.
-/
namespace ThinMatmul.RunClock
open PackedHistory ReaderPolicy
open ThinMatmul.Dyadic (Pair)
variable {s : Nat} {b : Batch} {l : List Batch}

def shift (ps : List Pair) (f : Frame Nat) (_ : Nat) :=
  (ps[f.prefixSets.length/4]?).elim 0 Pair.h

theorem prefix_length (P : Policy Nat l) (w : History l) (j : Nat) (u : List (List Nat))
    (f : Frame Nat) (hit : ideal P w u j = some f) :
    f.prefixSets.length = u.length+j := by
  induction l generalizing j u with
  | nil => contradiction
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases j with
    | zero => cases hit; rfl
    | succ j =>
      rw [ideal] at hit
      rw [ih _ _ _ _ hit,List.length_append,List.length_singleton]
      omega

theorem right_shift (P : Policy Nat l) (w : History l) (u : List Pair) (p : Pair)
    (v : List Pair) (j : Nat) (lo : 4*u.length ≤ j) (hi : j < 4*u.length+4)
    (f : Frame Nat) (hit : ideal P w [] j = some f) (z : Nat) :
    shift (u++p::v) f z = p.h := by
  rw [shift,prefix_length P w j _ f hit,List.length_nil,Nat.zero_add,
    show j/4 = u.length by omega,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

noncomputable section
open scoped Classical

def branch (A : Active (Fin s) b) (next : Rank b → Policy (Fin s) l) :
    Policy (Fin s) (b::l) :=
  (A,fun u => if h : ∃ i, A.exchange i = u then next h.choose
    else next ⟨0,bin_pos b.fit⟩)

theorem follow (A : Active (Fin s) b) (next : Rank b → Policy (Fin s) l) (r : Rank b) :
    (branch A next).2 (A.exchange r) = next r := by
  have ok : ∃ i, A.exchange i = A.exchange r := ⟨r,rfl⟩
  simp only [branch,dite_eq_left ok]
  rw [A.injective ok.choose_spec]

private theorem invariant (P : Policy Nat l) (w : History l)
    (u v : List (List Nat)) (j : Nat) (z : Nat) :
    ((ideal P w u j).filter (fun g => decide (g.reads 0 z))).isSome =
    ((ideal P w v j).filter (fun g => decide (g.reads 0 z))).isSome := by
  induction l generalizing u v j with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases j with
    | zero =>
      simp only [ideal,Option.filter,Frame.reads]
      split <;> rfl
    | succ j =>
      rw [ideal,ideal]
      exact ih _ _ _ _ _

variable (A : Active (Fin s) b) (next : Rank b → Policy (Fin s) l)
    (r : Rank b) (w : History l) (i : Fin s)

def bit (A : Active (Fin s) b) (r : Rank b) (i : Fin s) :=
  if 0 ≠ b.held ∧ i ∈ A.roots then some (decide (i ∈ A.exchange r)) else none

theorem first :
    choice 0 (PackedLink.natural (branch A next)) (r,w) i.val 0 = bit A r i := by
  simp only [choice,branch,PackedLink.natural,ideal,Frame.reads,execute,List.getElem?_cons_zero,
    Option.getD_some,PackedLink.exchange]
  simp [PackedLink.active,PackedLink.val_mem,bit,Option.filter]

theorem later (j : Nat) :
    choice 0 (PackedLink.natural (branch A next)) (r,w) i.val (j+1) =
      choice 0 (PackedLink.natural (next r)) w i.val j := by
  have step : (PackedLink.natural (branch A next)).2 ((PackedLink.active A).exchange r) =
      PackedLink.natural (next r) :=
    (PackedLink.step A (branch A next).2 r).trans (congrArg PackedLink.natural (follow A next r))
  let P := (PackedLink.natural (branch A next)).2
  change choice (bs := b::l) 0 (PackedLink.active A,P) (r,w) i.val (j+1) = _
  rw [choice,ideal,execute,List.getElem?_cons_succ,show P _ = _ from step,choice]
  have h := invariant (PackedLink.natural (next r)) w
    ([] ++ [(PackedLink.active A).exchange r]) [] j i.val
  revert h
  generalize (ideal _ _ _ _).filter _ = a
  generalize (ideal _ _ _ _).filter _ = c
  cases a <;> cases c <;> simp

end
end ThinMatmul.RunClock
