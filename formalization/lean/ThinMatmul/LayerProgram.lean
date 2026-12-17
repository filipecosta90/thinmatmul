import ThinMatmul.LayerRows
import ThinMatmul.FiniteCutsStorage

/-!
# Graded blocks and their compilation

Every step of a block has the same centered grade on its live slots.
Slots outside the block have grade zero. We test both endpoints of
each block, so a common endpoint can occur in two adjacent caches.
-/
namespace ThinMatmul.Layer
open Lean.Grind Std ThinMatmul.GradedExpansion ThinMatmul.GradedMoments
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} {A : Type v} [CommRing A] [LE A] {S : Type} {P : Nat}

structure Block (K : Type u) (S : Type) (A : Type v) [CommRing A] [LE A] (P : Nat) where
  steps : List (Step K S P)
  rows : List S
  grade : S → A
  digits : List (Digit A)
  law : rows.map grade = outcomes digits
  outside : ∀ s, s ∉ rows → grade s = 0
  main : ∀ f ∈ steps, ∀ s, grade (f s).main.1 = grade s
  rising : ∀ f ∈ steps, ∀ s a, a ∈ (f s).extra → grade a.1 = grade s + 1

namespace Block
variable (b : Block K S A P)

def slice : FiniteCuts.Slice A := ⟨S,b.rows,b.grade,b.digits,b.law ▸ List.Perm.refl _⟩

def run [CommRing K] := Layer.run b.steps

def raw (f : S → S × K) (d : Digit A) (empty : d.letters = []) : Block K S A P where
  steps := [fun s => Row.single (f s).1 (f s).2]
  rows := []
  grade _ := 0
  digits := [d]
  law := by simp [outcomes, empty]
  outside _ _ := rfl
  main _ _ _ := rfl
  rising g hg s a ha := by
    simp only [List.mem_singleton] at hg
    subst g
    exact False.elim (List.not_mem_nil ha)

end Block

abbrev Program (K : Type u) (S : Type) (A : Type v) [CommRing A] [LE A] (P : Nat) :=
  List (Block K S A P)

namespace Program
variable (l : Program K S A P)

def steps := l.flatMap Block.steps
def run [CommRing K] := Layer.run (steps l)

theorem run_append [CommRing K] (m : Program K S A P) (v : S → K) :
    run (l++m) v = run m (run l v) := by
  simp only [run, steps, List.flatMap_append, Layer.run_append]

theorem run_cons [CommRing K] (b : Block K S A P) (v : S → K) :
    run (b::l) v = run l (b.run v) := by
  simp only [run, steps, List.flatMap_cons, Layer.run_append, Block.run]

abbrev Piece (K : Type u) (S : Type) (A : Type v) [CommRing A] [LE A] (P : Nat) :=
  Nat × Block K S A P

def pieces : Program K S A P → Nat → List (Piece K S A P)
  | [], _ => []
  | b::bs, j => (j,b) :: pieces bs (j+b.steps.length)

theorem pieces_blocks (start : Nat) : (pieces l start).map Prod.snd = l := by
  induction l generalizing start with
  | nil => rfl
  | cons b bs ih => simp only [pieces, List.map_cons, ih]

theorem piece_step (start : Nat) (z : Piece K S A P) (hz : z ∈ pieces l start)
    (j : Nat) (lo : z.1 ≤ start+j) (hi : start+j < z.1+z.2.steps.length)
    (f : Step K S P) (hf : (steps l)[j]? = some f) : f ∈ z.2.steps := by
  induction l generalizing start j with
  | nil => simp [pieces] at hz
  | cons b bs ih =>
    rw [pieces, List.mem_cons] at hz
    change (b.steps ++ steps bs)[j]? = some f at hf
    rcases hz with e | hz
    · subst z
      simp only at hi ⊢
      rw [List.getElem?_append_left (by omega : j < b.steps.length)] at hf
      exact List.mem_of_getElem? hf
    · have after : start + b.steps.length ≤ z.1 := by
        clear ih lo hi hf
        generalize start + b.steps.length = i at *
        induction bs generalizing i with
        | nil => simp [pieces] at hz
        | cons a ls h =>
          simp only [pieces, List.mem_cons] at hz
          rcases hz with e | hz
          · subst z; exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_add_right _ _) (h _ hz)
      rw [List.getElem?_append_right (by omega : b.steps.length ≤ j)] at hf
      exact ih _ hz _ (by omega) (by omega) hf

theorem step_piece (start j : Nat) (f : Step K S P) (hf : (steps l)[j]? = some f) :
    ∃ z ∈ pieces l start, z.1 ≤ start+j ∧ start+j < z.1+z.2.steps.length := by
  induction l generalizing start j with
  | nil => simp [steps] at hf
  | cons b bs ih =>
    by_cases inside : j < b.steps.length
    · exact ⟨(start,b),by simp [pieces],Nat.le_add_right _ _,Nat.add_lt_add_left inside _⟩
    · change (b.steps ++ steps bs)[j]? = some f at hf
      rw [List.getElem?_append_right (by omega : b.steps.length ≤ j)] at hf
      obtain ⟨z,hm,lo,hi⟩ := ih (start+b.steps.length) _ hf
      exact ⟨z, List.mem_cons_of_mem _ hm,by omega,by omega⟩

def times (z : Piece K S A P) := (List.range (z.2.steps.length+1)).map (z.1 + ·)

def tests := (pieces l 0).flatMap fun z => (times z).map fun _ => z.2.slice

theorem test_block (s : FiniteCuts.Slice A) (hs : s ∈ tests l) :
    ∃ b ∈ l, s = b.slice := by
  obtain ⟨z,hz,hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hs
  exact ⟨z.2, by rw [← pieces_blocks l 0]; exact List.mem_map_of_mem hz,rfl⟩

theorem test_length : (tests l).length = (steps l).length + l.length := by
  suffices h : ∀ j, ((pieces l j).flatMap fun z => (times z).map fun _ => z.2.slice).length =
      (steps l).length + l.length from h 0
  intro j
  induction l generalizing j with
  | nil => rfl
  | cons b bs ih =>
    rw [pieces, List.flatMap_cons, List.length_append, List.length_map, ih]
    change (times (K := K) (P := P) (j,b)).length + _ = (b.steps ++ steps bs).length + _
    simp only [times, List.length_map, List.length_range, List.length_cons, List.length_append]
    omega

variable [DecidableLE A] (n : Nat)

def selected (z : Piece K S A P) :=
  z.2.rows.filter (extreme z.2.grade ((n:A)^6))

def cache := (pieces l 0).flatMap fun z =>
  (times z).flatMap fun j => (selected n z).map (j,·)

theorem cache_size : (cache l n).length = ((tests l).map (FiniteCuts.selected n)).sum := by
  unfold cache tests
  generalize pieces l 0 = zs
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.flatMap_cons, List.length_append, List.flatMap_cons, List.map_append,
      List.sum_append, ih]
    simp [List.length_flatMap, List.map_const', List.sum_replicate_nat, selected, FiniteCuts.selected,
      Block.slice, List.countP_eq_length_filter]

variable [CommRing K] [DecidableEq S]

def plan : Plan K S 1 P := compile (steps l) (fun j s => decide ((j,s) ∈ cache l n))

theorem covers (j : Nat) (s : S) (stop : (plan l n).stored j s) : (j,s) ∈ cache l n :=
  _root_.of_decide_eq_true stop

theorem evaluation (v : S → K) : (plan l n).eval v (steps l).length = run l v :=
  eval_compile _ _ _

variable [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]

theorem inside (z : Piece K S A P) (hz : z ∈ pieces l 0) (j : Nat) (s : S)
    (lo : z.1 ≤ j) (hi : j ≤ z.1+z.2.steps.length) (live : ¬(plan l n).stored j s) :
    -((n:A)^6) ≤ z.2.grade s ∧ z.2.grade s ≤ (n:A)^6 := by
  have nonneg : (0:A) ≤ (n:A)^6 := by
    rw [← Semiring.natCast_pow]
    exact OrderedRing.natCast_nonneg
  by_cases mem : s ∈ z.2.rows
  · have miss : ¬extreme z.2.grade ((n:A)^6) s := by
      intro ext
      have fit : j ∈ times z := List.mem_map.mpr ⟨j-z.1,List.mem_range.mpr (by omega),by omega⟩
      have inCache : (j,s) ∈ cache l n :=
        List.mem_flatMap.mpr ⟨z,hz,List.mem_flatMap.mpr ⟨j,fit,
          List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨mem,ext⟩,rfl⟩⟩⟩
      exact live (decide_eq_true inCache)
    unfold extreme at miss
    simp only [decide_eq_true_eq] at miss
    grind
  · rw [z.2.outside s mem]; grind

def window (z : {z // z ∈ pieces l 0}) : Window (plan l n) A where
  lo := z.val.1
  hi := z.val.1 + z.val.2.steps.length
  width := (n:A)^6
  positive := by rw [← Semiring.natCast_pow]; exact OrderedRing.natCast_nonneg
  grade _ := z.val.2.grade
  assigned _ _ := changes
  inside := inside l n z.val z.property
  increment := by
    intro j s e he lo hi _ _
    obtain ⟨f,hf,alts⟩ := source (steps l) (fun j s => decide ((j,s) ∈ cache l n)) j s e he
    have hm := piece_step l 0 z.val z.property j (by omega) (by omega) f hf
    rcases alts with ⟨h,a⟩ | ⟨h,b,hb⟩
    · rw [h,Semiring.natCast_zero,Semiring.add_zero]
      change z.val.2.grade ( (compile _ _).prev j s e) = _
      rw [a,z.val.2.main _ hm]
    · rw [h,Semiring.natCast_one]
      exact z.val.2.rising _ hm s ((plan l n).prev j s e,b) hb

def windows := (pieces l 0).attach.map (window l n)

theorem windows_size : (windows l n).length = l.length := by
  have h := congrArg List.length (pieces_blocks l 0)
  simpa only [windows,List.length_map,List.length_attach] using h

theorem cut (w : Window (plan l n) A) (hw : w ∈ windows l n) : w.width ≤ (n:A)^6 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hw
  exact Std.le_refl _

theorem tracks : (plan l n).Tracks (windows l n) := by
  intro j s e he _ _
  obtain ⟨f,hf,_⟩ := source (steps l) (fun j s => decide ((j,s) ∈ cache l n)) j s e he
  obtain ⟨z,hz,lo,hi⟩ := step_piece l 0 j f hf
  have mem : changes e ∈ ((windows l n).map (fun w => w.charge j s e)) := by
    apply List.mem_map.mpr
    refine ⟨window l n ⟨z,hz⟩, List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩,?_⟩
    simp only [Window.charge, window]
    exact ite_eq_left (by omega)
  unfold Plan.charged
  generalize (windows l n).map (fun w => w.charge j s e) = ys at mem ⊢
  induction ys with
  | nil => simp at mem
  | cons a ys ih =>
    rw [List.mem_cons] at mem
    rw [List.sum_cons]
    rcases mem with e | h
    · omega
    · have := ih h; omega

end Program
end ThinMatmul.Layer
