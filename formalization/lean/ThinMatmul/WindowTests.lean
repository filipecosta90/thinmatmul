import ThinMatmul.WindowBands

/-!
# Two signed tests for each active grade

Use an inclusive interval of storage times for each sequence. At a
shared endpoint all active tests apply. The total charge includes the
parameter of the whole block just once, regardless of its subdivisions.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedExpansion ThinMatmul.WeightedScan
open ThinMatmul.BlockVariance (normalize scale)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {S : Type} {P : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] {n : Nat}

namespace Band
variable (b : Band S A)

def z (n : Nat) (s : S) := scale A n b.τ * b.grade s

omit [DecidableLE A] in
theorem rescale (hn : 0 < n) (l : List S) :
    ((n*b.τ:Nat):A) * value (b.z n) l = value b.grade l := by
  have h := normalize (A := A) hn b.positive
  rw [Semiring.natCast_mul]
  induction l with
  | nil => simp [value,Semiring.mul_zero]
  | cons a l ih =>
    change (n:A) * (b.τ:A) * (b.z n a + value (b.z n) l) = b.grade a + value b.grade l
    rw [Semiring.left_distrib,ih,z]
    grind

def marked (n : Nat) (γ : A) (j t : Nat) (s : Tuple S t) : Bool :=
  decide (b.lo ≤ j ∧ j ≤ b.hi) &&
    (decide (3*(t:A)*γ ≤ value (b.z n) (entries t s)) ||
     decide (value (b.z n) (entries t s) ≤ -(3*(t:A)*γ)))

end Band

variable (l : List (Step K S P)) (bs : List (Band S A)) (all : Schedule S)
    (t : Nat) (γ : A)

def stop (n : Nat) (j : Nat) (s : Tuple S t) := bs.any (fun b => b.marked n γ j t s)

def checked (n : Nat) := plan (base l) t (stop bs t γ n)

variable (hn : 0 < n) (h : Covered l bs)
include hn h

def test (b : {b // b ∈ bs}) : Test (checked l bs t γ n) S n γ where
  lo := b.val.lo
  hi := b.val.hi
  τ := b.val.τ
  rows _ := all.entries
  z _ := b.val.z n
  label _ := entries t
  mem _ s _ _ := covered all t s
  stop := by
    intro j s lo hi stored
    have hit := ((Cutoff.stored_iff _ _ _ _).mp stored).2
    change bs.any _ = true
    apply List.any_eq_true.mpr
    refine ⟨b.val,b.property,?_⟩
    simp only [Band.marked,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨⟨lo,hi⟩,hit⟩
  assigned j _ := b.val.count j
  rise := by
    intro j s e he lo hi _ _
    rw [Band.rescale _ hn,Band.rescale _ hn]
    exact b.val.tensor_rise (h.1 _ b.property) j ⟨lo,hi⟩ t s e he

def tests := bs.attach.map (test l bs all t γ hn h)

def budget (bs : List (Band S A)) := (bs.map Band.τ).sum

theorem budget_eq : Test.sumTau (tests l bs all t γ hn h) = budget bs := by
  simp only [Test.sumTau,tests,List.map_map,Function.comp_def,test,budget]
  rw [List.attach_map_val]

omit hn h [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
    [OrderedRing A] [CommRing K] in
private theorem summand (l : List Nat) (x : Nat) (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hh
    · omega
    · have := ih hh; omega

theorem tracks (pos : 0 < γ) :
    (checked l bs t γ n).Tracks ((tests l bs all t γ hn h).map (Test.window pos)) := by
  intro j s e he _ _
  by_cases z : changes e = 0
  · rw [z]; exact Nat.zero_le _
  have valid : j < l.length := by
    change e ∈ choices (base l) j t s at he
    cases t with
    | zero => have : e = [] := List.mem_singleton.mp he; subst e; exact False.elim (z rfl)
    | succ t =>
      rw [next] at he
      obtain ⟨a,ha,_⟩ := List.mem_flatMap.mp he
      have edge : [a] ∈ (base l).edges j s.1 := by
        rw [single_edges]; exact List.mem_map.mpr ⟨a,ha,rfl⟩
      obtain ⟨f,hf,_⟩ := Layer.source _ _ j s.1 [a] edge
      exact (List.getElem?_eq_some_iff.mp hf).choose
  obtain ⟨b,hb,hj,on⟩ := h.2 j valid
  apply summand
  apply List.mem_map.mpr
  let a := test l bs all t γ hn h ⟨b,hb⟩
  have ha : a ∈ tests l bs all t γ hn h := List.mem_map.mpr ⟨_,List.mem_attach _ _,rfl⟩
  refine ⟨Test.window pos a,List.mem_map.mpr ⟨a,ha,rfl⟩,?_⟩
  change (if b.lo ≤ j ∧ j+1 ≤ b.hi then b.count j e else 0) = changes e
  unfold Band.Active at hj
  rw [ite_eq_left hj,Band.count,ite_eq_left on]

end ThinMatmul.WindowPower
