import ChainStage
import RootCompletion

/-! Reserved Fourier columns on both vector legs. The program acts
independently on each copy, quotient coordinate and tag, and never
depends on register contents outside those addresses. -/
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw cleared Factor exponent)
open PackedRestriction (Slot Dimensions Wire)
open PackedReserve (Within)
open IntegralAlgebra.BodyColumns (Grid along along_eval along_bits)
open IntegralAlgebra.BodyColumns.Action (extend extend_bits)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B H d b c : ℕ} {hm : 0 < m}
  {S T X J : Type} {xs : List X} {js : List J} {s : Schedule S}
  {w : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

private theorem extend_at (e : T ↪ S) (fs : StepList hm T c) (v : S → K hm) (t : T) :
    Layer.run (raw (fs.map (extend e))) v (e t) =
      Layer.run (raw fs) (fun k => v (e k)) t := by
  induction fs generalizing v with
  | nil => rfl
  | cons g fs ih =>
    change Layer.run (raw (fs.map (extend e))) (Layer.applyStep (extend e g).raw v) (e t) =
      Layer.run (raw fs) (Layer.applyStep g.raw (fun k => v (e k))) t
    rw [ih]
    apply congrArg (fun z => Layer.run (raw fs) z t)
    funext i
    have he : ∃ u, e u = e i := ⟨i,rfl⟩
    have eq : (extend e g).raw (e i) = (g.raw i).map e := by
      simp only [Factor.raw,IntegralLayers.coeffs,extend,dite_eq_left he,e.injective he.choose_spec,
        Layer.Row.map,List.map_map,Function.comp_def]
    rw [Layer.applyStep,eq,Layer.Row.eval_map]
    rfl

theorem vector_columns (dst : BlockAddr H xs js R d ↪ S)
    (g : Grid hm c B d A L M R cap side f) (width : c ≤ P)
    (depth : 3*d ≤ w.steps) (pow : d ≤ w.power) :
    Columns n D C P B s false w dst g := by
  let proj : BlockAddr H xs js R d → Wire R d := fun t => t.2.2.2
  let put : BlockAddr H xs js R d → Wire R d → BlockAddr H xs js R d :=
    fun t z => (t.1,t.2.1,t.2.2.1,z)
  let fs := (g.fs.map (along proj put)).map (extend dst)
  let code : Program hm n D C P B s false w := {
    fs := fs.map (Graded.widenStep width)
    depth := by simpa only [fs,List.length_map,g.depth] using depth
    power := by
      rw [Graded.widen_pow]
      have eq : exponent fs = exponent g.fs := by
        simp only [fs,exponent,List.map_map,Function.comp_def,along,extend]
      exact eq.trans_le (g.exp.trans_le pow)
    bits := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact extend_bits dst _ (along_bits proj put g.fs g.bits) _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    grade := by simp }
  refine ⟨code,?_⟩
  intro v i x j data hv z
  change Layer.run (raw (fs.map _)) v _ = _
  rw [Graded.widen_run,extend_at]
  exact (along_eval proj put (fun z => (i,x,j,z)) (fun _ => rfl) (fun _ => rfl) g.fs
    (fun k => v (dst k)) z).trans (congrArg (fun u => Layer.run (raw g.fs) u z) (funext hv))

end
end ThinMatmul.ChainRows
