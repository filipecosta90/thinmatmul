import ThinMatmul.WindowMultiProof

/-!
Pointwise grade bounds. Every centered bit lies in [−1,1].
The outer sequence uses the digits of the readers. Every inner
sequence uses at most one extra grade bit per root.
-/
namespace ThinMatmul.WindowScore
open Lean.Grind Std GradedMoments BlockVariance BlockVariance.Reader
open WindowShear
open Layer (Bias)
attribute [local instance] Semiring.natCast
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [Field A] [LE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {N k P Q : Nat}

def Within (n : Nat) (x : A) := -(n:A) ≤ x ∧ x ≤ (n:A)

theorem Within.zero (n : Nat) : Within n (0:A) := by
  have h : 0 ≤ (n:A) := OrderedRing.natCast_nonneg
  unfold Within; grind

theorem Within.raise {x : A} {m n : Nat} (b : Within m x) (h : m ≤ n) : Within n x := by
  have := OrderedRing.natCast_le_natCast_of_le (R:=A) _ _ h
  unfold Within at *
  grind

theorem outcomes_within (l : List (Digit A)) (x : A) (hx : x ∈ outcomes l) :
    Within l.length x := by
  induction l generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp hx
    exact Within.zero _
  | cons b l ih =>
    obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    have ht := ih y hy
    have lo := b.bit.lo
    have hi := b.bit.hi
    unfold Within at *
    rw [List.length_cons,Semiring.natCast_succ,values]
    split <;> grind

theorem outer (l : List (Reader K N)) (x : Labels (roots l)) :
    Within (moves l).length (centered A l x) := by
  have e := List.mem_map_of_mem (f:=centered A l) ((allLabels (roots l)).covers x)
  rw [Reader.law] at e
  have h := outcomes_within _ _ e
  rw [digits,List.length_map] at h
  exact h

variable (bias : Bias A) (h : Nat) (l : List (Root K P))

theorem one_shear (p : Nat) (dir : Bool) (z : Cells (h+1) l) :
    Within l.length ((shear bias h p 1 dir l).grade z) := by
  have e := List.mem_map_of_mem (f:=(shear bias h p 1 dir l).grade)
    ((slots (h+1) l).covers z)
  rw [← shear_rows h l bias p 1 dir, (shear bias h p 1 dir l).law] at e
  have t := outcomes_within _ _ e
  rw [shear_bits] at t
  exact t

theorem inner (b : Layer.Block K (Cells (h+1) l) A P) (hb : b ∈ blocks bias h l)
    (z : Cells (h+1) l) : Within l.length (b.grade z) := by
  have each (p : Nat) (hm : b ∈ matchingBlocks bias h l p) :
      Within l.length (b.grade z) := by
    simp only [matchingBlocks,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl
    · exact Within.zero _
    · exact one_shear bias h l p true z
    · exact one_shear bias h l p false z
    · exact one_shear bias h l p true z
  exact (List.mem_append.mp hb).elim (each 0) (each 1)

theorem varied (D : Labels l → Matrices l) (bound : P ≤ Q)
    (b : Layer.Block K (Cells (h+1) l) A Q)
    (hb : b ∈ widenProgram bound (varyBlocks bias h l D)) (z : Cells (h+1) l) :
    Within l.length (b.grade z) := by
  obtain ⟨a,ha,rfl⟩ := widenProgram_mem bound hb
  have e := List.mem_map_of_mem (f:=layout) ha
  rw [vary_layout] at e
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp e
  have cg : c.grade = a.grade := congrArg (fun i => i.2.2.1) eq
  have out := inner bias h l c hc z
  rw [cg] at out
  exact out

end ThinMatmul.WindowScore
