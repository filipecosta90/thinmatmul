import ThinMatmul.WindowShearLabels

/-!
# Local corrections after a parallel diagonal map

One correction is applied on every copy, including the spare if
cropping is postponed. Each row retains exactly its original list of
coefficients. The extra copy remains zero throughout.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Step Bias Program Wire)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P Q : Nat} {S : Type}

abbrev Place (h : Nat) (S : Type) := (Fin h × S) × Unit

def parallelStep (h : Nat) (f : Step K S Q) : Step K (Place h S) Q :=
  fun z => (f z.1.2).map fun t => ((z.1.1,t),())

def parallel (h : Nat) (fs : List (Step K S Q)) : List (Step K (Place h S) Q) :=
  fs.map (parallelStep h)

variable (h : Nat) (fs : List (Step K S Q))

omit [CommRing K] in
theorem parallel_length : (parallel h fs).length = fs.length := List.length_map _

omit [CommRing K] in
theorem parallel_fixed (g : Step K (Place h S) Q) (hg : g ∈ parallel h fs) :
    Fixed (fun z => z.1.1) g := by
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  intro z
  refine ⟨rfl,?_⟩
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  rfl

omit [CommRing K] in
/-- Projecting the row back to the original part gives the very
same main edge and list of extra edges, with their coefficients. -/
theorem parallel_edges (g : Step K (Place h S) Q) (hg : g ∈ parallel h fs) :
    ∃ f ∈ fs, ∀ z, (g z).map (fun i => i.1.2) = f z.1.2 := by
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  refine ⟨f,hf,?_⟩
  intro z
  simp only [parallelStep,Layer.Row.map,List.map_map,Function.comp_def,
    show (fun x : S × K => (x.1,x.2)) = id from rfl,List.map_id]

theorem parallel_run (v : Place h S → K) (j : Fin h) (s : S) :
    Layer.run (parallel h fs) v ((j,s),()) = Layer.run fs (fun t => v ((j,t),())) s := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change Layer.run (parallel h fs) (Layer.applyStep (parallelStep h f) v) _ =
      Layer.run fs (Layer.applyStep f (fun t => v ((j,t),()))) s
    rw [ih]
    have eq : (fun t => Layer.applyStep (parallelStep h f) v ((j,t),())) =
        Layer.applyStep f (fun t => v ((j,t),())) := funext fun t => Layer.Row.eval_map _ _ _
    rw [eq]

theorem run_zero : Layer.run fs (fun _ => 0) = fun _ => 0 := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change Layer.run fs (Layer.applyStep f (fun _ => 0)) = _
    have eq : Layer.applyStep f (fun _ => 0) = fun _ => 0 := by
      funext s
      change (f s).eval (fun _ => 0) = 0
      simp only [Layer.Row.eval,GradedExpansion.Plan.sumOn,Layer.Row.read,Semiring.mul_zero,
        AddCommMonoid.zero_add]
      induction (f s).extra with
      | nil => rfl
      | cons a l ih => simp [Layer.Row.read,Semiring.mul_zero,ih,AddCommMonoid.zero_add]
    rw [eq,ih]

section Follow
variable (bias : Bias A) (h : Nat) (a : Root K P) (fs : List (Step K (Sigma a.I) Q))
    (v : Fin h × Sigma a.I → K)

theorem follow (j : Fin h) (s : Sigma a.I) :
    Layer.run (parallel h fs) (execute bias h [a] (fun z => v z.1)) ((j,s),()) =
      Layer.run fs (a.factor.A.f (fun t => v (j,t))) s := by
  erw [parallel_run,run_active]
  rfl

/-- The same composition without an intermediate crop. -/
theorem follow_pad (j : Fin (h+1)) (s : Sigma a.I) :
    let x := Wire.eval (Wire.pads h [a.factor]) (fun z => v z.1)
    let y := Program.run (blocks bias h [a]) x
    Layer.run (parallel (h+1) fs) y ((j,s),()) =
      if hj : j.val < h then Layer.run fs
        (a.factor.A.f (fun t => v (⟨j.val,hj⟩,t))) s else 0 := by
  dsimp only
  erw [parallel_run,run_blocks,Wire.pads_eq,tensor_factor]
  change Layer.run fs (fun t => pad (repeatMap a.factor.A.f v) (j,t)) s = _
  by_cases hj : j.val < h
  · simp only [pad,hj,dite_true,repeatMap]; rfl
  · simp only [pad,hj,dite_false,run_zero]

end Follow
end ThinMatmul.WindowShear
