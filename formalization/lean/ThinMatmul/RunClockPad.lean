import ThinMatmul.RunClockWindow
import ThinMatmul.RunClockGroups
import ThinMatmul.ReaderPolicyBudgetLink

/-!
# Omitting the empty batches of the run

A vacant batch has only one rank. Removing it and reinstating it in
the controller preserves the entire adaptive policy, including the
continuations on malformed class inputs. No extra packed integer is
needed for these positions.
-/
namespace ThinMatmul.RunClock
open PackedHistory ReaderPolicy
variable {R : Type} {s : Nat} {l u : List Batch} {b : Batch}

def prune : {l u : List Batch} → Padding l u → Policy R u → Policy R l
  | _,_,.nil,_ => ()
  | _,_,.keep _ p,(A,P) => (A,fun x => prune p (P x))
  | _,_,.skip _ p,(_,P) => prune p (P [])

def Forced : {l : List Batch} → Policy R l → Prop
  | [],_ => True
  | b::_,(_,P) => (b.s = 0 → ∀ x, P x = P []) ∧ ∀ x, Forced (P x)

theorem restores (p : Padding l u) (P : Policy R u) (valid : Forced P) :
    p.policy (prune p P) = P := by
  induction p with
  | nil => cases P; rfl
  | keep b p ih =>
    obtain ⟨A,P⟩ := P
    exact Prod.ext rfl (funext fun x => ih _ (valid.2 x))
  | skip leg p ih =>
    obtain ⟨A,P⟩ := P
    have eq : A = Padding.inactive leg := by
      obtain ⟨roots,nd,e⟩ := A
      have empty : roots = [] := List.eq_nil_of_length_eq_zero e
      subst roots
      rfl
    exact Prod.ext eq.symm (funext fun x => (ih _ (valid.2 [])).trans (valid.1 rfl x).symm)

theorem forced_branch (A : Active (Fin s) b) (next : Rank b → Policy (Fin s) l)
    (ok : ∀ i, Forced (next i)) : Forced (branch A next) := by
  unfold branch
  rw [Forced]
  constructor
  · intro empty x
    have single (i j : Rank b) : i = j := by
      have len : A.roots = [] := List.eq_nil_of_length_eq_zero (A.size.trans empty)
      apply A.injective
      have h (r) : A.exchange r = [] := List.eq_nil_of_length_eq_zero (by
        rw [(A.legal r).2]; have := b.fit; omega)
      rw [h i,h j]
    split <;> split <;> exact congrArg next (single _ _)
  · intro x
    split <;> exact ok _

namespace Config
variable {c : Counts} (a : Config) (ps : List ThinMatmul.Dyadic.Pair) (w : State s c)

theorem forced : Forced (a.policy ps w) := by
  induction ps generalizing c with
  | nil => exact True.intro
  | cons p ps ih =>
    rw [policy]
    unfold play
    refine forced_branch _ _ fun i => forced_branch _ _ fun j => ?_
    refine forced_branch _ _ fun r => forced_branch _ _ fun t => ?_
    exact ih _

def nonempty := (a.batches ps c).filter fun b => decide (0 < b.s)

def pad (c : Counts) : Padding (a.nonempty (c := c) ps) (a.batches ps c) :=
  Padding.removing _

noncomputable def packed : Policy (Fin s) (a.nonempty (c := c) ps) :=
  prune (a.pad ps c) (a.policy ps w)

theorem restored : (a.pad ps c).policy (a.packed ps w) = a.policy ps w :=
  restores _ _ (a.forced ps w)

theorem packed_law (v : History (a.batches ps c)) (i : Fin s) :
    Timetable 0 (PackedLink.natural ((a.pad ps c).policy (a.packed ps w))) v
      i.val (shift ps) ps := by
  rw [a.restored]
  exact a.timetable ps w v i

end Config
end ThinMatmul.RunClock
