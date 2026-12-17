import ThinMatmul.PackedHistory

/-!
# Recovering the adaptive decisions on one leg

Only the list of classes in a *completed* reader batch or the corresponding
held rank is needed to advance the policy. A frame gives the active roots
before this check, including in the first bad batch. All later frames are
absent. The state also retains the exchange sets in chronological order.
-/
namespace ThinMatmul.ReaderPolicy
open ThinMatmul.PackedHistory
variable {R : Type} {b : Batch} {l : List Batch}

abbrev Held := (b : Batch) → List Batch → Option (Rank b)
abbrev Bits (R : Type) := Nat → R → Bool

structure Frame (R : Type) where
  prefixSets : List (List R)
  batch : Batch
  roots : List R

def Frame.reads (f : Frame R) (a : Fin 3) (r : R) : Prop :=
  a ≠ f.batch.held ∧ r ∈ f.roots

instance [DecidableEq R] (f : Frame R) (a : Fin 3) (r : R) :
    Decidable (f.reads a r) := by unfold Frame.reads; infer_instance

/-- Check just the held rank on the held leg and just the count of
exchanged classes on either of the two reader legs. -/
def choose (a : Fin 3) (h : Held) (l : List Batch) (A : Active R b) (f : R → Bool) :
    Option (List R) :=
  if a = b.held then (h b l).map A.exchange
  else if (A.roots.filter f).length = b.k then some (A.roots.filter f) else none

def inspect (a : Fin 3) (h : Held) (x : Bits R) :
    {l : List Batch} → Policy R l → List (List R) → Nat → Nat → Option (Frame R)
  | [], _, _, _, _ => none
  | b::_, (A,_), u, _, 0 => some ⟨u,b,A.roots⟩
  | _::l, (A,P), u, t, i+1 =>
    (choose a h l A (x t)).bind fun v => inspect a h x (P v) (u ++ [v]) (t+1) i

theorem causal (a : Fin 3) (h : Held) (x y : Bits R) (P : Policy R l)
    (u : List (List R)) (t i : Nat)
    (e : ∀ j, t ≤ j → j < t+i → x j = y j) :
    inspect a h x P u t i = inspect a h y P u t i := by
  induction l generalizing u t i with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    cases i with
    | zero => rfl
    | succ i =>
      rw [inspect,inspect,e t (by omega) (by omega)]
      cases choose a h l A (y t) with
      | none => rfl
      | some v => exact ih _ _ _ _ fun j lo hi => e j (by omega) (by omega)

theorem stopped (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R l)
    (u : List (List R)) (t i j : Nat)
    (e : inspect a h x P u t i = none) (le : i ≤ j) :
    inspect a h x P u t j = none := by
  induction l generalizing u t i j with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    cases i with
    | zero => contradiction
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [inspect] at e ⊢
        cases c : choose a h l A (x t) with
        | none => rfl
        | some v =>
          rw [c] at e
          exact ih _ _ _ i j e (by omega)

theorem bad_rank (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R (b::l))
    (u : List (List R)) (t i : Nat) (hold : a = b.held) (bad : h b l = none) :
    inspect a h x P u t (i+1) = none := by
  obtain ⟨A,P⟩ := P
  simp [inspect,choose,hold,bad]

theorem wrong_count (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R (b::l))
    (u : List (List R)) (t i : Nat) (read : a ≠ b.held)
    (bad : (P.1.roots.filter (x t)).length ≠ b.k) :
    inspect a h x P u t (i+1) = none := by
  obtain ⟨A,P⟩ := P
  simp [inspect,choose,read,bad]

/-- The true frame from a ranked history. -/
def ideal : {l : List Batch} → Policy R l → History l → List (List R) →
    Nat → Option (Frame R)
  | [], _, _, _, _ => none
  | b::_, (A,_), _, u, 0 => some ⟨u,b,A.roots⟩
  | _::_, (A,P), (r,w), u, i+1 =>
    ideal (P (A.exchange r)) w (u ++ [A.exchange r]) i

def Matches (a : Fin 3) (h : Held) (x : Bits R) :
    {l : List Batch} → Policy R l → History l → Nat → Prop
  | [], _, _, _ => True
  | b::l, (A,P), (r,w), t =>
    (a = b.held → h b l = some r) ∧
    (a ≠ b.held → ∀ z ∈ A.roots, x t z = true ↔ z ∈ A.exchange r) ∧
    Matches a h x (P (A.exchange r)) w (t+1)

theorem filter_exchange (A : Active R b) (r : Rank b) (f : R → Bool)
    (e : ∀ z ∈ A.roots, f z = true ↔ z ∈ A.exchange r) :
    A.roots.filter f = A.exchange r := by
  have sub := (A.legal r).1
  refine List.Sublist.eq_of_length_le ?_ (List.Sublist.length_le ?_)
  · apply nested A.distinct List.filter_sublist sub
    intro z hz
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hz
    exact (e z mem).mp ok
  · apply nested A.distinct sub List.filter_sublist
    intro z hz
    exact List.mem_filter.mpr ⟨sub.subset hz,(e z (sub.subset hz)).mpr hz⟩

theorem choose_exact (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R (b::l))
    (w : History (b::l)) (t : Nat) (e : Matches a h x P w t) :
    choose a h l P.1 (x t) = some (P.1.exchange w.1) := by
  obtain ⟨A,P⟩ := P
  obtain ⟨r,w⟩ := w
  obtain ⟨hold,read,_⟩ := e
  by_cases c : a = b.held
  · simp [choose,c,hold c]
  · simp [choose,c,filter_exchange A r (x t) (read c),(A.legal r).2]

theorem inspect_exact (a : Fin 3) (h : Held) (x : Bits R) (P : Policy R l)
    (w : History l) (u : List (List R)) (t i : Nat) (e : Matches a h x P w t) :
    inspect a h x P u t i = ideal P w u i := by
  induction l generalizing u t i with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    cases i with
    | zero => rfl
    | succ i =>
      have c : choose a h l A (x t) = some (A.exchange r) :=
        choose_exact a h x (l := l) (b := b) (A,P) (r,w) t e
      rw [inspect,c,ideal]
      exact ih _ _ _ _ _ e.2.2

end ThinMatmul.ReaderPolicy
