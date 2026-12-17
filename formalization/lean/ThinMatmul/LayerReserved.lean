import ThinMatmul.LayerChain
import ThinMatmul.MultiProgram
import ThinMatmul.MultiRepeat

/-!
# Implementing the repeated first map

The first map is specified only on one unreserved product. At
each pass, its independent transforms and the additional reserve
are injected together into copy words. Different passes may use
different word lengths, alphabets, and copy assignments.
-/
namespace ThinMatmul.Layer.Chain
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiTerminal
open ThinMatmul.Copies (XIndex combine major minor schedule)
open ThinMatmul.MultiState (Implementation)

variable {E : Type} [Field E] {d b k t N P n g R B : Nat}
    (r : Rank (copies E d b k)) (c : Chain E (XIndex d b) (Fin r.terms))

def splitTerm (w : Fin (repeatCopies t r).terms) : Fin t × Fin r.terms :=
  let z := Fin.cast (repeat_terms t r) w
  (major (width_pos z) z, minor (width_pos z) z)

theorem joinTerm (w : Fin (repeatCopies t r).terms) :
    repeated t r (splitTerm r w).1 (splitTerm r w).2 = w := by
  simp [splitTerm,repeated]

structure Budget (t N P n g R B : Nat) : Prop where
  positive : 0 < t ∧ 0 < d ∧ 0 < b
  store : (t*d)*(b*b) ≤ N
  space : N ≤ (t*d)*(b*b)*2^(g*n^2*R)
  fan : P ≤ 2^(g*n)
  count : 10*c.count ≤ g*n*R
  localFit : c.Fits t N P (B*n^8)

/-- Compile with the same number of passes, no matter how many
copies are reserved. The proof chooses an action list, an initial
packing and an output slot for every repeated rank term. -/
theorem implementation (budget : Budget r c t N P n g R B)
    (identity : ∀ x w, c.eval x w = first r x w) :
    Nonempty (Implementation (repeatCopies t r) n g R B) := by
  obtain ⟨ht,hd,hb⟩ := budget.positive
  let input := Layout.ofSchedule (schedule (t*d) b b) (N := N)
    (by simp [schedule]; exact budget.store)
  let src := fun (u : Fin t) (i : XIndex d b) => input.put (combine u i.1,i.2)
  let entry := fun s => (input.get s).getD
    (⟨0,Nat.mul_pos ht hd⟩,⟨0,hb⟩,⟨0,hb⟩)
  obtain ⟨code,dst,len,size,ok⟩ := c.implement ht budget.localFit src
  let slot := fun w : Fin (repeatCopies t r).terms =>
    dst (splitTerm r w).1 (splitTerm r w).2
  refine ⟨⟨Fin N,P,code,entry,slot,?_,?_⟩⟩
  · intro x w
    let u := (splitTerm r w).1
    let i := (splitTerm r w).2
    have read : (x ∘ entry) ∘ src u = fun j => x (combine u j.1,j.2) := by
      funext j
      simp [entry,src,Layout.read]
    change Sequence.apply code (x ∘ entry) (dst u i) = _
    rw [ok,read,identity,← repeat_first]
    exact congrArg (first (repeatCopies t r) x) (joinTerm r w)
  · exact ⟨by rw [len]; exact budget.count,budget.fan,fun z hz => (size z hz).1,
      fun z hz => Nat.le_trans (size z hz).2 budget.space⟩

end ThinMatmul.Layer.Chain
