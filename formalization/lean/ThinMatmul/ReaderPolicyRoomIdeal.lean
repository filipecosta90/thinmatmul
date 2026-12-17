import ThinMatmul.ReaderPolicyRoomPrefix

/-!
# Checking the visit rule directly on the lists of the packed policy

An active root has a Boolean class, read off from the exchange set.
At most one of two candidate outputs is active on each move. The
second move is held exactly when the first move was ordinary.
No conditions are imposed on unsuccessful executions.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader PackedHistory
open ThinMatmul.Dyadic (Pair)
universe u
variable {K : Type u} [CommRing K] {N : Nat} {bs : List Batch}
    {l : List (Reader K N)} {a : Reader K N}

/-- None on an inactive root. Otherwise return its exchange bit. -/
def choice (leg : Fin 3) (P : Policy Nat bs) (w : History bs) (z t : Nat) : Option Bool :=
  ((ideal P w [] t).filter (fun g => decide (g.reads leg z))).map
    (fun _ => decide (z ∈ (execute P w)[t]?.getD []))

def TwoMoves (x : Nat → Option Bool) (j : Nat) :=
  (x j = none ∨ x (j+1) = none) ∧ (x (j+2) = none ∨ x (j+3) = none) ∧
    (x j = some false ∨ x (j+1) = some false ↔ x (j+2) = none ∧ x (j+3) = none)

/-- Input to the guard theorem, expressed entirely in terms of the
ideal history and scheduled shifts. Only one root is considered. -/
def Timetable (leg : Fin 3) (P : Policy Nat bs) (w : History bs) (z : Nat)
    (shift : Frame Nat → Nat → Nat) (ps : List Pair) :=
  ∀ (u : List Pair) (p : Pair) (v : List Pair), ps = u ++ p::v →
    TwoMoves (choice leg P w z) (4*u.length) ∧
    ∀ j, 4*u.length ≤ j → j < 4*u.length+4 →
      ∀ g, ideal P w [] j = some g → g.reads leg z → shift g z = p.h

namespace Setup
variable (s : Setup l) (i : Cursor a l) (q : Word l)

def Encodes (x : Nat → Option Bool) :=
  ∀ (k : Fin a.m), x k.val = (s.source i k q).map (fun _ => (i.label q k).fst)

theorem scheduled (w : History s.batches) (valid : s.Valid q w)
    (timed : s.layout = DyadicBlock.clock l) :
    s.Encodes i q (choice s.leg s.policy w i.index) := by
  intro k
  have h : s.layout.time i k = k.val := by rw [timed]; rfl
  rw [← h,choice,← s.exact_frame q w valid]
  change (s.source i k q).map _ = _
  cases e : s.source i k q with
  | none => rfl
  | some f =>
    simp only [Option.map_some,Option.some.injEq]
    rw [Bool.eq_iff_iff,decide_eq_true_eq]
    exact (s.exact_class i k q w valid f e).symm

theorem idle_slot {x : Nat → Option Bool} (h : s.Encodes i q x)
    {j : Nat} (e : x j = none) : s.IdleAt i q j := by
  intro k eq
  rw [← eq,h] at e
  exact Option.map_eq_none_iff.mp e

theorem read_slot {x : Nat → Option Bool} (h : s.Encodes i q x)
    {j : Nat} (lt : j < a.m) {b : Bool} (e : x j = some b) : s.ReadAt i q j b := by
  let k : Fin a.m := ⟨j,lt⟩
  have r := (h k).symm.trans e
  exact ⟨k,rfl,Option.map_eq_some_iff.mp r⟩

theorem single_slot {x : Nat → Option Bool} (h : s.Encodes i q x) {j : Nat}
    (lt : j+1 < a.m) (disj : x j = none ∨ x (j+1) = none)
    {b : Bool} (e : x j = some b ∨ x (j+1) = some b) : s.ActiveAt i q j b := by
  rcases disj with d|d <;> rcases e with e|e
  · rw [d] at e; contradiction
  · exact .inr ⟨s.idle_slot i q h d,s.read_slot i q h lt e⟩
  · exact .inl ⟨s.read_slot i q h (by omega) e,s.idle_slot i q h d⟩
  · rw [d] at e; contradiction

private theorem one_bit {x : Nat → Option Bool} {j : Nat}
    (present : ¬ (x j = none ∧ x (j+1) = none)) :
    ∃ b, x j = some b ∨ x (j+1) = some b := by
  cases hj : x j with
  | some b => exact ⟨b,.inl rfl⟩
  | none =>
    cases hj' : x (j+1) with
    | none => exact (present ⟨hj,hj'⟩).elim
    | some b => exact ⟨b,.inr rfl⟩

theorem visit_of_rule {x : Nat → Option Bool} (h : s.Encodes i q x)
    {j : Nat} (len : j+4 ≤ a.m) (rule : TwoMoves x j) : s.Visit i q j := by
  obtain ⟨first,second,held⟩ := rule
  by_cases idle : x (j+2) = none ∧ x (j+3) = none
  · exact .inl ⟨s.single_slot i q h (by omega) first (held.mpr idle),
      s.idle_slot i q h idle.1,s.idle_slot i q h idle.2⟩
  · obtain ⟨b,active⟩ := one_bit idle
    refine .inr ⟨?_,b,s.single_slot i q h (by omega) second active⟩
    by_cases no : x j = none ∧ x (j+1) = none
    · exact .inl ⟨s.idle_slot i q h no.1,s.idle_slot i q h no.2⟩
    · obtain ⟨c,r⟩ := one_bit no
      cases c
      · exact (idle (held.mp r)).elim
      · exact .inr (s.single_slot i q h (by omega) first r)

theorem follows_timetable (w : History s.batches) (valid : s.Valid q w)
    (timed : s.layout = DyadicBlock.clock l) (ps : List Pair)
    (len : 4*ps.length ≤ a.m)
    (law : Timetable s.leg s.policy w i.index s.shift ps) :
    s.Follows i q ps := by
  intro u p v eq
  obtain ⟨rule,shift⟩ := law u p v eq
  rw [eq,List.length_append,List.length_cons] at len
  refine ⟨s.visit_of_rule i q (s.scheduled i q w valid timed) (by omega) rule,?_⟩
  intro k lo hi g e
  obtain ⟨frame,reads⟩ := (s.exact_source i k q w valid g).mp e
  rw [timed,DyadicBlock.time] at frame
  exact shift _ lo hi g frame reads

end Setup
end ThinMatmul.ReaderPolicy
