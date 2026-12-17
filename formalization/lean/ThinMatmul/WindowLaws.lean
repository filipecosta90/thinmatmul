import ThinMatmul.WindowStatistics
import ThinMatmul.WindowReader

/-!
# Both distributions on the padded addresses

The distribution of a shear is read from its actual scheduled
block. A swap has grade zero everywhere. For the outer grade, a
flat number of working positions at each label is sufficient.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.GradedMoments
open ThinMatmul.BlockVariance (scale gap normalize normalize_gap)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A]
    {P Q n d : Nat} (bias : Bias A) (h : Nat) (l : List (Root K P))

theorem layer_law (hn : 0 < n) (few : l.length ≤ 2*d) (p : Nat) (dir : Bool) :
    Distributed (fun z => scale A n 2 * (shear bias h p 1 dir l).grade z)
      (gap A n d) (slots (h+1) l).entries := by
  have hτ : 0 < 2 := by decide
  apply from_grades (digits := (shear bias h p 1 dir l).digits) hn hτ
    (normalize hn hτ) (normalize_gap hn d)
  · apply Std.le_trans (variance_range _).2
    rw [List.length_map,shear_bits,← Semiring.natCast_pow,← Semiring.natCast_mul]
    exact OrderedRing.natCast_le_natCast_of_le _ _ (Nat.le_trans few (by simp; omega))
  · rw [← shear_rows h l bias p 1 dir,← (shear bias h p 1 dir l).law,List.map_map]
    exact List.Perm.refl _

theorem inner_law (hn : 0 < n) (few : l.length ≤ 2*d)
    (b : Layer.Block K (Cells (h+1) l) A P) (hb : b ∈ blocks bias h l) :
    Distributed (fun z => scale A n 2 * b.grade z) (gap A n d) (slots (h+1) l).entries := by
  have each (p : Nat) (hm : b ∈ matchingBlocks bias h l p) :
      Distributed (fun z => scale A n 2 * b.grade z) (gap A n d) (slots (h+1) l).entries := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact .zero _ (fun _ _ => Semiring.mul_zero _)
    · exact layer_law bias h l hn few p true
    · exact layer_law bias h l hn few p false
    · exact layer_law bias h l hn few p true
  exact (List.mem_append.mp hb).elim (each 0) (each 1)

theorem varied_law (hn : 0 < n) (few : l.length ≤ 2*d) (D : Labels l → Matrices l)
    (bound : P ≤ Q) (b : Layer.Block K (Cells (h+1) l) A Q)
    (hb : b ∈ widenProgram bound (varyBlocks bias h l D)) :
    Distributed (fun z => scale A n 2 * b.grade z) (gap A n d) (slots (h+1) l).entries := by
  obtain ⟨a,ha,rfl⟩ := widenProgram_mem bound hb
  have e := List.mem_map_of_mem (f := layout) ha
  rw [vary_layout] at e
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp e
  have cg : c.grade = a.grade := congrArg (fun i => i.2.2.1) eq
  have out := inner_law bias h l hn few c hc
  rw [cg] at out
  exact out

end ThinMatmul.WindowShear

namespace ThinMatmul.Window.Split
open Lean.Grind Std ThinMatmul.Layer ThinMatmul.WindowShear ThinMatmul.GradedMoments
open ThinMatmul.BlockVariance (scale gap normalize normalize_gap bits digits neutral unchanged labels_law)
open ThinMatmul.ReaderResidue (Digits Shape)
open ThinMatmul.WindowPower (Tape)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N m n d τ B : Nat}
    {D : Digits N m} {p : D.Labels → Shape N} (h : Nat) (hN : 2 ≤ N)

def places (h : Nat) (p : D.Labels → Shape N) : Schedule (Physical h p) :=
  ((Schedule.fin (h+1)).pair ((ReaderResidue.parts p).schedule D.schedule)).pair
    ⟨[()],fun _ => List.mem_cons_self⟩

include hN in
theorem outer_law (hn : 0 < n) (ht : 0 < τ)
    (flat : ∀ x, (p x).schedule.size = B)
    (small : variance (bits A D.moves) ≤ (d:A)*(τ:A)^2) :
    Distributed (fun z => scale A n τ * score A h p z) (gap A n d) (places h p).entries := by
  let l := [root (K := A) (p := p) hN []]
  have fit : ∀ x, multiplicity l x = B := by
    intro x
    change (p x.1).schedule.size * 1 = B
    exact (Nat.mul_one _).trans (flat x.1)
  let decode : Labels l → _ := fun x => D.toTuple x.1
  have order : (allLabels l).entries.map decode = (BlockVariance.tuples D.moves).entries := by
    rw [← D.tuple_order]
    change ((D.schedule.pair ⟨[()],fun _ => List.mem_cons_self⟩).entries.map
      (fun z => D.toTuple z.1)) = _
    simp [Schedule.pair,List.map_flatMap]
    generalize D.schedule.entries = names
    induction names <;> simp_all only [List.flatMap_nil,List.map_nil,List.flatMap_cons,List.singleton_append,List.map_cons]
  have law := labels_law A (h+1) l fit decode (List.Perm.of_eq order)
  apply from_grades (digits := digits A D.moves ++ [neutral A ((h+1)^l.length*B)]) hn ht
    (normalize hn ht) (normalize_gap hn d)
  · rw [unchanged]; exact small
  · have eq := law.map (fun x => scale A n τ * x)
    simp only [List.map_map,Function.comp_def] at eq
    simp only [score,Digits.centered_eq]
    exact eq

end ThinMatmul.Window.Split
