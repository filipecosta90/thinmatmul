import ThinMatmul.WindowShort
import ThinMatmul.WindowShearChunk

/-!
# One block grade across many windows

A tape records steps charged to the block and additional, shorter
intervals for the shear layers. Concatenation shifts only the latter.
Closing the tape adds one interval for the entire block.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind ThinMatmul.Layer ThinMatmul.WindowShear
universe u v
variable {K : Type u} {S : Type} {P : Nat} {A : Type v} [CommRing A] {g : S → A}

def shift (k : Nat) (b : Band S A) : Band S A :=
  ⟨k + b.lo,k + b.hi,b.τ,b.positive,b.grade,fun j => b.charge (j-k)⟩

structure Tape (K : Type u) (P : Nat) (g : S → A) where
  steps : List (Step K S P)
  inner : List (Band S A)
  pay : Nat → Bool
  law : ∀ b ∈ inner, b.Law steps
  ends : ∀ b ∈ inner, b.hi ≤ steps.length
  outer : ∀ j f, steps[j]? = some f → ∀ s,
    g (f s).main.1 = g s ∧ ∀ a ∈ (f s).extra, g a.1 = g s + (if pay j then 1 else 0)
  covered : ∀ j, j < steps.length → pay j = false →
    ∃ b ∈ inner, b.Active j ∧ b.charge j = true

namespace Tape
variable (x y : Tape K P g)

def join : Tape K P g where
  steps := x.steps ++ y.steps
  inner := x.inner ++ y.inner.map (shift x.steps.length)
  pay j := if j < x.steps.length then x.pay j else y.pay (j - x.steps.length)
  law := by
    intro b hb j f hf hj
    rcases List.mem_append.mp hb with hb | hb
    · have endx := x.ends b hb
      have hi := hj.2
      rw [List.getElem?_append_left (by omega)] at hf
      exact x.law b hb _ _ hf hj
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      simp only [Band.Active,shift] at hj
      rw [List.getElem?_append_right (by omega)] at hf
      exact y.law a ha _ _ hf ⟨by omega,by omega⟩
  ends := by
    intro b hb
    rw [List.length_append]
    rcases List.mem_append.mp hb with hb | hb
    · exact Nat.le_trans (x.ends b hb) (Nat.le_add_right _ _)
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      exact Nat.add_le_add_left (y.ends a ha) _
  outer := by
    intro j f hf
    split
    · rename_i lt
      rw [List.getElem?_append_left lt] at hf
      exact x.outer _ _ hf
    · rename_i ge
      rw [List.getElem?_append_right (by omega)] at hf
      exact y.outer _ _ hf
  covered := by
    intro j hj miss
    rw [List.length_append] at hj
    split at miss
    · rename_i lt
      obtain ⟨b,hb,h1,h2⟩ := x.covered j lt miss
      exact ⟨b,List.mem_append_left _ hb,h1,h2⟩
    · rename_i ge
      obtain ⟨b,hb,h1,h2⟩ := y.covered _ (by omega) miss
      unfold Band.Active at h1
      exact ⟨shift x.steps.length b,List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),
        ⟨by simp only [shift]; omega,by simp only [shift]; omega⟩,h2⟩

theorem sum_join : budget (x.join y).inner = budget x.inner + budget y.inner := by
  simp only [budget,join,List.map_append,List.map_map,Function.comp_def,shift,List.sum_append]

def corrections (fs : List (Step K S P)) (rise : ∀ f ∈ fs, ∀ s, g (f s).main.1 = g s ∧
    ∀ e ∈ (f s).extra, g e.1 = g s + 1) : Tape K P g where
  steps := fs
  inner := []
  pay _ := true
  law := by simp
  ends := by simp
  outer := fun _ f hf => rise f (List.mem_of_getElem? hf)
  covered := by simp

variable (τ : Nat) (pos : 0 < τ)

def bands := (⟨0,x.steps.length,τ,pos,g,x.pay⟩ : Band S A) :: x.inner

theorem sum : budget (x.bands τ pos) = τ + budget x.inner := rfl

theorem valid : Covered x.steps (x.bands τ pos) := by
  constructor
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · exact fun j f hf _ => x.outer j f hf
    · exact x.law b h
  · intro j hj
    cases hp : x.pay j with
    | true => exact ⟨_,List.mem_cons_self,⟨Nat.zero_le _,hj⟩,hp⟩
    | false =>
      obtain ⟨b,hb,hb1,hb2⟩ := x.covered j hj hp
      exact ⟨b,List.mem_cons_of_mem _ hb,hb1,hb2⟩

theorem last : ∀ b ∈ x.bands τ pos, b.hi ≤ x.steps.length := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact Nat.le_refl _
  · exact x.ends b hb

end Tape
end ThinMatmul.WindowPower
