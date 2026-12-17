import LiveResult

/-! A successful reading of each window recovers the state needed
by the next one. This also separates distinct histories at block exit. -/
namespace ThinMatmul.LiveChart
open PackedBranch PackedBranch.Parallel
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open PackedHistory (History)
open MultiTensor (delta)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {n d s I m : ℕ} {hm : 0 < m}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {q : Plan s jobs F G} {u : Site n d s jobs V}

open Cut
open BlockVariance (Tuple)
variable {j : History (jobs.map Job.batch)} {o : Cut.Order u F}
abbrev Payload := List (List ℕ)

structure Log (o : Cut.Order u F) (j : History (jobs.map Job.batch)) where
  code : Piece u F → Selected 0 j → Code s
  got : Piece u F → Selected 0 j → Payload
  prior : ∀ p ∈ o.seq, ∀ a b, (∀ r ∈ o.seq, Starts p r → r.2.post.length < p.2.post.length → got r a = got r b) →
    code p a = code p b
  unique : ∀ a b, (∀ p ∈ o.seq, got p a = got p b) → a = b

namespace Log
variable (dlog : Log o j)

def Reads (w : Selected 0 j) (x : Tuple u.word) :=
  ∀ p ∈ o.seq, Live.applyProgram (p.2.schedule (dlog.code p w))
    (raw (D u p.1) p.2.ps (p.2.join.symm x).2) = some (dlog.got p w)

variable {x y : Tuple u.word} {v w : Selected 0 j}

theorem same_after (hx : dlog.Reads v x) (hy : dlog.Reads w y) (k : ℕ)
    (e : (serial u.word x).drop k = (serial u.word y).drop k) :
    ∀ p ∈ o.seq, k ≤ p.2.start → dlog.got p v = dlog.got p w := by
  intro p hp
  induction p using WellFounded.induction
    (measure (fun p : Piece u F => p.2.post.length)).wf with
  | h p ih =>
    intro le
    have code := dlog.prior p hp v w (by
      intro r hr h lt
      exact ih r lt hr (le.trans ((Nat.le_add_right _ _).trans h)))
    have eq := congrArg (List.drop (p.2.start-k)) e
    rw [List.drop_drop,List.drop_drop,Nat.add_sub_of_le le] at eq
    have loc := (p.2.same_suffix eq).1
    have a := hx p hp
    rw [code,loc,hy p hp] at a
    exact (Option.some.inj a).symm

theorem same (hx : dlog.Reads v x) (hy : dlog.Reads w x) : v = w :=
  dlog.unique _ _ fun p hp => dlog.same_after hx hy 0 rfl p hp (Nat.zero_le _)

def prev (p : Piece u F) (x : Tuple u.word) := p.2.past (p.2.join.symm x).1

theorem prev_eq (p : Piece u F) (x : Tuple u.word) :
    prev p x = (serial u.word x).drop p.2.stop := by
  obtain ⟨⟨a,b⟩,rfl⟩ := p.2.join.surjective x
  rw [prev,Equiv.symm_apply_apply,p.2.later]

theorem advance {p : Piece u F} (hp : p ∈ o.seq)
    (hx : dlog.Reads v x) (hy : dlog.Reads w y) (eq : prev p x = prev p y) :
    dlog.code p v = dlog.code p w := by
  rw [prev_eq,prev_eq] at eq
  exact dlog.prior p hp _ _ fun r hr h _ => dlog.same_after hx hy _ eq r hr h

def choose (p : Piece u F) (b : List Entry) : Code s :=
  if h : ∃ v, ∃ x, dlog.Reads v x ∧ prev p x = b then dlog.code p h.choose
  else dlog.code p ⟨j,VectorBranch.fixed_of_numbers (by decide : 4 ≤ 4) j j rfl⟩

theorem choice (p : Piece u F) (hp : p ∈ o.seq) (hx : dlog.Reads v x) :
    dlog.choose p (prev p x) = dlog.code p v := by
  have h : ∃ w, ∃ y, dlog.Reads w y ∧ prev p y = prev p x := ⟨v,x,hx,rfl⟩
  rw [choose,dite_eq_left h]
  obtain ⟨y,hy,e⟩ := h.choose_spec
  exact dlog.advance hp hy hx e

end Log
end
end ThinMatmul.LiveChart
