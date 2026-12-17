import StraightRoots
import ChainStageColumns

/-! Load from arbitrary array positions, and use the output positions themselves
for all intermediate Fourier data. -/
namespace ThinMatmul.Aspect.Scale
open IntegralAlgebra SmoothOrders PackedFourier ChainRows
open IntegralAlgebra.RootSteps (Slot load bound view select_load port wire wire_port slots slots_size ys zs pickY pickZ)
open IntegralAlgebra.BodyColumns (inv power power_raw power_bits inv_bits)
open IntegralAlgebra.BodyColumns.Action (Entry)
open IntegralLayers (Factor Coeff raw cleared exponent)
open MultiState (Config Shape Leg)
open Interpolate (prod)
open Panel (total total_congr)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s n H p d Q B : ℕ} {hm : 0 < m} {T : Type} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m w)

open IntegralAlgebra.BodyColumns.Action (extend extend_bits)
open scoped Classical
variable {S U : Type} {c : ℕ}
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


def send (G : Config s) (p₀ : Ports H (G.wires (fun _ => C)) S) (i : Fin H) :
    Slot G.Point s C ↪ S where
  toFun u := atPort p₀ i (wire G u) (MultiTensor.mem_pair (G.points_all _)
    ((BatchRestriction.axes_mem _ _).mpr (fun j => (u.2 j).isLt)))
  inj' := by
    intro u v e
    have eq : wire G u = wire G v := congrArg (fun x => x.2.1) (p₀.injective e)
    refine Prod.ext (show u.1 = v.1 from congrArg (fun t : G.Wire => t.1) eq) ?_
    funext j
    exact Fin.ext (congrArg (fun t => t.2 j) eq)

variable {L : Schedule S} {xs : List U}

theorem loaded [DecidableEq U] (G : Config s)
    (h : H = 1) (p₀ : Ports H (G.wires (fun _ => C)) S) (q : Ports H xs S)
    (f : U → G.Wire → K hm) (pick : G.Point → (Fin s → ℕ) → U) (A : RootCells hm s C)
    (width : C ≤ Q) (pos : 0 < C)
    (edge : ∀ i a b, Height (orders m) (A i a b).cleared (2^B))
    (ok : ∀ v u, Layer.run (raw (program hm G.Point A (List.finRange s))) (load xs pick v) u =
      total xs (fun x => v x * f x (wire G u))) :
    Realizes n d 7 Q B L false ⟨s+4,4,s⟩ p₀ q f := by
  let i : Fin H := ⟨0,by omega⟩
  let e := send G p₀ i
  let read := fun z => (locate e z).bind fun u =>
    if hh : pick u.1 (view u.2) ∈ xs then some (atPort q i _ hh) else none
  let fs := program hm G.Point A (List.finRange s)
  let code : Program hm n d 7 Q B L false ⟨s,0,s⟩ := {
    fs := (fs.map (extend e)).map (Graded.widenStep width)
    depth := by simp [fs,root_depth]
    power := by
      rw [Graded.widen_pow]
      have eq : exponent (fs.map (extend e)) = exponent fs := by
        simp only [exponent,List.map_map,Function.comp_def,extend]
      rw [eq,show exponent fs = s by rw [show fs = _ from rfl, integral,List.length_finRange]]
    bits := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      exact extend_bits e _ (edges hm G.Point A _ edge) _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    grade := by simp }
  let loadCode := Program.wire hm n d 7 Q B L false read
  refine Realizes.weaken (u:=⟨s,0,s⟩+wiring) ⟨code.seq loadCode,?_⟩
    (show s+1 ≤ s+4 by omega) (show 0+1 ≤ 4 by decide) (by exact le_rfl)
  intro v a hv j x hx
  have ji : j = i := Fin.ext (by omega)
  subst j
  have pr : e (port G pos x) = atPort p₀ i x hx := by
    apply congrArg p₀
    exact Prod.ext rfl (Subtype.ext (wire_port G pos x hx))
  rw [← pr]
  change Layer.run (raw (loadCode.fs ++ ((fs.map (extend e)).map (Graded.widenStep width)))) v _ = _
  have ra (a b : StepList hm S Q) : raw (a ++ b) = raw a ++ raw b := List.map_append
  rw [ra,Layer.run_append,Graded.widen_run,extend_at]
  have eq : (fun k => Layer.run (raw loadCode.fs) v (e k)) = load xs pick (a i) := by
    funext u
    change Layer.run (raw (Graded.wire hm n d 7 Q L read).fs) v (e u) = _
    rw [Graded.wire_eval]
    simp only [read,locate_at,Option.bind_some,load]
    split
    · exact hv _ _ _
    · rfl
  rw [eq,show fs = program hm G.Point A (List.finRange s) from rfl,ok,wire_port G pos x hx]

end
end ThinMatmul.Aspect.Scale
