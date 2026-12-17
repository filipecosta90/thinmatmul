import WindowAssemble
import WindowGrid

set_option maxHeartbeats 650000
set_option maxRecDepth 4600
namespace ThinMatmul.ChainRows
open IntegralAlgebra
open IntegralLayers (raw)
open PackedRestriction (Slot Dimensions Wire wires)
open PackedReserve (Within embed wires_all)
open MultiTensor (mem_pair)
open MultiState (Coord schedule)
open PackedBranch (allocate allocate_mem label_eq)
open PackedDigit (cross)
open Panel (total total_congr)
open IntegralAlgebra.BodyColumns (Grid)
variable {m n D C P B H d b c I u v t : ℕ} {hm : 0 < m}
  {S X Y J : Type} {xs : List X} {ys : List Y} {js : List J} {s : Schedule S}
  {matrix : Bool} {w w' : Limit} {A L M R : Dimensions} {cap : Within d M R}
  {side : Fin 3} {f : Slot → Wire M d → K hm}

open IntegralLayers (cleared Factor exponent)
open IntegralAlgebra.BodyColumns (along along_eval along_bits)
open IntegralAlgebra.BodyColumns.Action (extend extend_bits)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {T : Type} {Q : ℕ}
private theorem apply_fill (e : T ↪ S) (fs : StepList hm T c) (v : S → K hm) (t : T) :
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


def vectorRibbon [DecidableEq S] (dst : BlockAddr H xs js R d ↪ S)
    (g : Grid hm c B d A L M R cap side f) (width : c ≤ P)
    (depth : 3*d ≤ w.steps) (pow : d ≤ w.power) :
    ColumnRibbon n D C P B s false w dst g := by
  let proj : BlockAddr H xs js R d → Wire R d := fun t => t.2.2.2
  let put : BlockAddr H xs js R d → Wire R d → BlockAddr H xs js R d :=
    fun t z => (t.1,t.2.1,t.2.2.1,z)

  let fs := (g.fs.map (along proj put)).map (Explicit.padding (blocksOn ..) dst)
  let t : Ribbon hm S P := ⟨fs.map (Graded.widenStep width),[]⟩
  refine ⟨t,?_⟩
  have eq : fs = (g.fs.map (along proj put)).map (extend dst) :=
    by unfold fs;rw [Explicit.padding_eq]
  unfold t
  rw [eq]
  let gs := (g.fs.map (along proj put)).map (extend dst)
  constructor
  · refine ⟨?_,?_,?_,by simp⟩
    · simpa only [List.length_map,g.depth] using depth
    · change exponent (gs.map _) ≤ w.power
      rw [Graded.widen_pow]
      have poweq : exponent gs = exponent g.fs := by
        simp only [gs,exponent,List.map_map,Function.comp_def,along,extend]
      exact poweq.trans_le (g.exp.trans_le pow)
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact extend_bits dst _ (along_bits proj put g.fs g.bits) _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
  intro v i x j data hv z
  change Layer.run (raw (gs.map _)) v _ = _
  rw [Graded.widen_run,apply_fill]
  exact (along_eval proj put (fun z => (i,x,j,z)) (fun _ => rfl) (fun _ => rfl) g.fs
    (fun k => v (dst k)) z).trans (congrArg (fun u => Layer.run (raw g.fs) u z) (funext hv))

@[macro_inline] def largerColumn {dst : BlockAddr H xs js R d ↪ S}
    {g : Grid hm c b d A L M R cap side f} (wide : P ≤ Q)
    (z : ColumnRibbon n D C P B s matrix w dst g) :
    ColumnRibbon n D C Q B s matrix w dst g := by
  let t := z.val
  refine ⟨⟨t.fs.map (Graded.widenStep wide),t.bs⟩,?_,?_⟩
  · refine ⟨?_,?_,?_,?_⟩
    · exact (List.length_map ..).trans_le z.property.1.depth
    · exact (Graded.widen_pow wide _).trans_le z.property.1.power
    · intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact z.property.1.bits _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    · intro h
      obtain ⟨b,hb,g,c⟩ := z.property.1.grade h
      exact ⟨b.widen wide,congrArg (List.map (Graded.widenStep wide)) hb,g,c⟩
  intro v i x j data hv a
  exact (congrFun (Graded.widen_run wide t.fs v) _).trans (z.property.2 v i x j data hv a)

end ThinMatmul.ChainRows
