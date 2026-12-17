import ThinMatmul.PackedFourierXCopies

/-! Append the normalization as a genuine sparse layer. It has one
source per output, zero grade, and a common denominator equal to one
power of the modulus per root in the bundle. -/
namespace ThinMatmul.PackedFourier.X
open Lean.Grind SpareCopies Layer WindowPower IntegralLayers
universe u v w
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {A : Type w} [CommRing A] [LE A]
  {h P t τ : Nat} {f : Copies.Hom R K} {L : R}

def power (z : Coeff f L 1) : (t : Nat) → Coeff f L t
  | 0 => Coeff.idle f L 0
  | t+1 => (power z t).times z

theorem power_raw (z : Coeff f L 1) (t : Nat) : (power z t).raw = z.raw^t := by
  induction t with
  | zero => exact (Semiring.pow_zero _).symm
  | succ t ih => exact (congrArg (· * z.raw) ih).trans (Semiring.pow_succ _ _).symm

variable (bias : Bias A) (h : Nat) (l : List (SpareCopies.Factor K)) (s : Support l P)
    (z : Coeff f L 1) (t : Nat)

def factor : IntegralLayers.Factor f L (cells (h+1) l) P :=
  ⟨t,fun i => Row.single i (power z t)⟩

def scaled :=
  blocks bias h 1 l s ++ [Wire.block bias (fun i => some (i,z.raw^t))]

noncomputable def normalize :=
  compile f L h (Program.steps (blocks bias h 1 l s)) ++ [factor (P:=P) h l z t]

theorem scale_cost :
    (normalize bias h l s z t).length = 6*l.length+3 ∧
    exponent (normalize bias h l s z t) = (6*l.length+2)*h+t := by
  unfold normalize
  rw [List.length_append,(count ..).2,blocks_depth]
  refine ⟨rfl,?_⟩
  rw [exponent,List.map_append,List.sum_append]
  rw [← exponent,(count ..).1,blocks_depth]
  simp [factor]

variable (ok : ∀ a ∈ l, Nonempty (Lift f L a.A))

include ok in
theorem scale_steps :
    raw (normalize bias h l s z t) = Program.steps (scaled bias h l s z t) := by
  rw [normalize,raw,List.map_append,← raw,raw_eq (blocks_clear bias h _ _ ok)]
  unfold scaled
  simp only [Program.steps,List.flatMap_append]
  refine congrArg (Program.steps (blocks bias h 1 l s) ++ ·) ?_
  change [fun i => Row.single (P:=P) i (power z t).raw] =
    [fun i => Row.single (P:=P) i (z.raw^t)]
  rw [power_raw]

include ok in
theorem scale_run :
    Layer.run (raw (normalize bias h l s z t)) = scale (z.raw^t) ∘ layers h 1 l := by
  rw [scale_steps bias h l s z t ok]
  change Program.run (scaled bias h l s z t) = _
  funext v
  rw [scaled,Program.run_append,run_blocks,Program.run_cons,Wire.run_block]
  rfl

variable (ht : 0 < τ)

include ok in
theorem scale_valid :
    let b := bands (scaled bias h l s z t) ht
    let fs := raw (normalize bias h l s z t)
    Covered fs b ∧ (∀ a ∈ b, a.hi ≤ fs.length) ∧ budget b = 9*τ := by
  dsimp only
  rw [scale_steps bias h l s z t ok]
  exact ⟨covered ..,deadline _ ht,budget_eq ..⟩

theorem scale_grade {b : Band (cells (h+1) l) A}
    (hb : b ∈ bands (scaled bias h l s z t) ht) :
    b.τ = τ ∧ ((∀ i, b.grade i = 0) ∨
    ∃ ds : List (GradedMoments.Digit A), ds.length = l.length ∧
      (Layout.cellSchedule h l).entries.map b.grade = GradedMoments.outcomes ds) := by
  obtain ⟨e,u,hu,eq⟩ := from_block _ ht hb
  refine ⟨e,?_⟩
  rw [eq]
  rcases List.mem_append.mp hu with hu|hu
  · rw [← Program.pieces_blocks (blocks bias h 1 l s) 0] at hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact (grade_cases ht bias h l s (List.mem_map_of_mem ha)).2
  · obtain rfl := List.mem_singleton.mp hu
    exact .inl (fun _ => rfl)

end ThinMatmul.PackedFourier.X
