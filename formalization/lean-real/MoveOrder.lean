import LivePhysical

/-! A constructive permutation of a variable-length tuple. Locate each
requested digit by first occurrence, preserving all other positions. -/
set_option autoImplicit false
namespace ThinMatmul.LiveChart
open BlockVariance

@[instance_reducible] private def eqMove : DecidableEq Move := fun a b =>
  decidable_of_iff (a.offset = b.offset ∧ a.second = b.second) (by
    cases a; cases b; simp)
attribute [local instance] eqMove

structure Shuffle (l r : List Move) where
  read : Tuple l ≃ Tuple r
  score : ∀ i, center ℝ r (read i) = center ℝ l i

namespace Shuffle
variable {l r s : List Move}

def pass (l : List Move) : Shuffle l l := ⟨Equiv.refl _,fun _ => rfl⟩

def thenDo (p : Shuffle l r) (q : Shuffle r s) : Shuffle l s :=
  ⟨p.read.trans q.read,fun i => (q.score _).trans (p.score i)⟩

def head (a : Move) (p : Shuffle l r) : Shuffle (a::l) (a::r) :=
  ⟨(Equiv.refl a.Slot).prodCongr p.read,fun i =>
    congrArg (· + a.centered ℝ i.1) (p.score i.2)⟩

def swap (a b : Move) (l : List Move) : Shuffle (a::b::l) (b::a::l) :=
  ⟨⟨fun x => (x.2.1,x.1,x.2.2),fun x => (x.2.1,x.1,x.2.2),
     fun _ => rfl,fun _ => rfl⟩,
    fun x => (add_right_comm (center ℝ l x.2.2) (b.centered ℝ x.2.1) (a.centered ℝ x.1)).symm⟩

def insert (a : Move) (r : List Move) (h : a ∈ r) : Shuffle (a :: r.erase a) r := by
  match r with
  | [] => exact False.elim (List.not_mem_nil h)
  | b::r =>
    by_cases e : b = a
    · subst b
      rw [List.erase_cons_head]
      exact pass _
    · rw [List.erase_cons_tail (by simpa using e)]
      exact (swap a b _).thenDo (head b (insert a r
        ((List.mem_cons.mp h).resolve_left (Ne.symm e))))

def make (l r : List Move) (h : l.Perm r) : Shuffle l r := by
  match l with
  | [] =>
    have e : r = [] := List.eq_nil_of_length_eq_zero h.length_eq.symm
    subst r
    exact pass _
  | a::l =>
    have ha : a ∈ r := h.subset List.mem_cons_self
    have hr := h.erase a
    rw [List.erase_cons_head] at hr
    exact (head a (make l _ hr)).thenDo (insert a r ha)

end Shuffle
end ThinMatmul.LiveChart
