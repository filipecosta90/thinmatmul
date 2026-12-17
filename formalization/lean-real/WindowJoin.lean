import WindowWire
import WindowStack
set_option autoImplicit false
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open IntegralLayers (Coeff Factor raw cleared exponent)
open MultiTensor (delta)
open Panel (total)
open BodyColumns.Action (extend extend_bits extend_run pad pad_image)
attribute [local instance high] wired
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P B d t : ℕ} {hm : 0 < m} {I : Type}
namespace SeqCode
variable {X : Type} {Y Z : I → Type} {F : (Σ i,Y i) → X → K hm} {G : ∀ i, Z i → Y i → K hm}

@[macro_inline] def join [DecidableEq X] (i₀ : List I) (allI : ∀ i, i ∈ i₀)
    (c : SeqCode P B d F) (g : ∀ i, SeqCode P B t (G i))
    (ys : ∀ i, List (Y i)) (nd : ∀ i, (ys i).Nodup) (all : ∀ i y, y ∈ ys i) :
    SeqCode P B (d+t) (fun (z : Σ i,Z i) x =>
      total (ys z.1) (fun y => G z.1 z.2 y * F ⟨z.1,y⟩ x)) := by
  have hc := c.2.2
  let orig := c
  let c := c.val
  let h := fun i => (g i).val
  have le := fun i => (g i).2.2
  obtain ⟨gs,len,scale,bits,run⟩ := parallel (fun i => (h i).fs)
    le (fun i => (h i).bits) (fun i => (h i).scale)
  let j := fun z : Σ i,Z i => (⟨z.1,(h z.1).entry z.2⟩ : Σ i,Y i)
  have inj : Function.Injective j := by
    rintro ⟨i,z⟩ ⟨l,w⟩ e
    obtain rfl : i = l := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) ((h i).inj (eq_of_heq (Sigma.mk.inj e).2))
  let entries := i₀.flatMap (fun i => (ys i).map (Sigma.mk i))
  have full : ∀ y : Σ i,Y i, y ∈ entries := fun y =>
    List.mem_flatMap.mpr ⟨y.1,allI y.1,List.mem_map.mpr ⟨y.2,all _ _,rfl⟩⟩
  have eq : enlarge (P:=P) (hm:=hm) c.entry (probe entries c.entry) = extend c.entry :=
    enlarge_eq ⟨c.entry,c.inj⟩ _ (probe_locate entries full (⟨c.entry,c.inj⟩ : (Σ i,Y i) ↪ X))
  refine ⟨⟨c.entry ∘ j,c.inj.comp inj,gs.map (enlarge c.entry (probe entries c.entry)) ++ c.fs,?_,?_⟩,?_,?_⟩
  all_goals try simp only [eq]
  · intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (extend_bits _ _ bits f) (c.bits f)
  · simp only [exponent,List.map_append,List.sum_append,List.map_map,Function.comp_def,extend]
    exact (congrArg₂ (· + ·) scale c.scale).trans rfl
  · rintro ⟨i,z⟩ x
    change Layer.run (raw (gs.map (extend c.entry) ++ c.fs))
        (@delta X (K hm) _ (fun a b => Classical.propDecidable (a=b)) (c.entry ⟨i,(h i).entry z⟩)) x = _
    erw [VectorBranch.Circuit.pad_delta _ c.inj,raw,List.map_append,Layer.run_append]
    change Layer.run (raw c.fs)
      (Layer.run (raw (gs.map (extend c.entry))) (pad c.entry (@delta _ _ _ (fun a b => Classical.propDecidable (a = b)) ⟨i,(h i).entry z⟩))) x = _
    erw [extend_run _ c.inj,run_slice _ _ run i,funext ((g i).cert.correct z),pad_comp _ c.inj]
    exact (orig.cert.input (Sigma.mk i) (slice_inj _) (F':=fun y => F ⟨i,y⟩)
      (fun _ _ => rfl)).apply_sum (ys i) (nd i) (all i) (G i z) x
  · simp only [List.length_append,List.length_map,len]
    exact (Nat.add_le_add_left hc _).trans_eq (Nat.add_comm ..)


end SeqCode
end ThinMatmul.IntegralAlgebra.Recover
