import VectorBranchNode

/-!
# Running the child circuits in parallel

The children have different coordinate sets and need not have equal
depth. Pad each empty list with an identity layer before taking the
direct sum of the first steps. No common denominator is needed here.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open IntegralLayers (Coeff Factor raw cleared exponent)
open MultiTensor (delta)
open Panel (total)
open BodyColumns.Action (extend extend_bits extend_run pad pad_image)
noncomputable section
open Classical
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m P B d t : ℕ} {hm : 0 < m} {I : Type}
namespace Stack

abbrev Plain (hm : 0 < m) (P : ℕ) (S : Type) :=
  Layer.Step (Coeff (extension hm).h (m : E m) 0) S P

theorem front {S : Type} (fs : StepList hm S P) (le : fs.length ≤ d+1)
    (bits : ∀ f ∈ cleared fs, EdgeBits m B f) (e : exponent fs = 0) :
    ∃ (g : Plain hm P S) (gs : StepList hm S P), gs.length ≤ d ∧ exponent gs = 0 ∧
      EdgeBits m B (Factor.cleared ⟨0,g⟩) ∧
      (∀ f ∈ cleared gs, EdgeBits m B f) ∧
      ∀ v, Layer.run (raw fs) v = Layer.run (raw gs) (Layer.applyStep (Factor.raw ⟨0,g⟩) v) := by
  cases fs with
  | nil =>
    refine ⟨fun i => Layer.Row.single i (Coeff.idle _ _ 0),[],Nat.zero_le _,rfl,?_,bits,?_⟩
    · intro i z hz
      obtain rfl := List.mem_singleton.mp hz
      simp only [Factor.cleared,IntegralLayers.coeffs,Layer.Row.single,Coeff.idle,
        Lean.Grind.Semiring.pow_zero]
      exact Height.weaken (IntegralAlgebra.one _).height Nat.one_le_two_pow
    · intro v
      exact (Factor.idle_raw (h:=(extension hm).h) (L:=(m:E m)) (P:=P) (m:=0) v).symm
  | cons f fs =>
    obtain ⟨k,g⟩ := f
    change k + exponent fs = 0 at e
    obtain ⟨rfl,h⟩ := Nat.add_eq_zero_iff.mp e
    exact ⟨g,fs,Nat.le_of_succ_le_succ le,h,bits _ List.mem_cons_self,
      fun f hf => bits f (List.mem_cons_of_mem _ hf),fun _ => rfl⟩

variable {X : I → Type}

def first (g : ∀ i, Plain hm P (X i)) :
    Factor (extension hm).h (m:E m) (Σ i, X i) P :=
  ⟨0,fun z => (g z.1 z.2).map (Sigma.mk z.1)⟩

theorem run_first (g : ∀ i, Plain hm P (X i)) (v : (Σ i, X i) → K hm) (i : I) (x : X i) :
    Layer.applyStep (first g).raw v ⟨i,x⟩ =
      Layer.applyStep (Factor.raw ⟨0,g i⟩) (fun y => v ⟨i,y⟩) x := by
  have h : (first g).raw ⟨i,x⟩ = ((Factor.raw ⟨0,g i⟩) x).map (Sigma.mk i) := by
    simp only [Factor.raw,IntegralLayers.coeffs,first,Layer.Row.map,List.map_map,Function.comp_def]
  rw [Layer.applyStep,h,Layer.Row.eval_map]
  rfl

theorem bits_first (g : ∀ i, Plain hm P (X i))
    (h : ∀ i, EdgeBits m B (Factor.cleared ⟨0,g i⟩)) : EdgeBits m B (first g).cleared := by
  rintro ⟨i,x⟩ e he
  rcases List.mem_cons.mp he with rfl|he
  · exact h i x _ List.mem_cons_self
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact h i x _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩))

theorem parallel (fs : ∀ i, StepList hm (X i) P) (le : ∀ i, (fs i).length ≤ d)
    (bits : ∀ i, ∀ f ∈ cleared (fs i), EdgeBits m B f) (e : ∀ i, exponent (fs i) = 0) :
    ∃ gs : StepList hm (Σ i, X i) P, gs.length = d ∧ exponent gs = 0 ∧
      (∀ f ∈ cleared gs, EdgeBits m B f) ∧
      ∀ v i x, Layer.run (raw gs) v ⟨i,x⟩ =
        Layer.run (raw (fs i)) (fun y => v ⟨i,y⟩) x := by
  induction d generalizing fs with
  | zero =>
    refine ⟨[],rfl,rfl,by simp [cleared],?_⟩
    intro v i x
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (le i))]
    rfl
  | succ d ih =>
    choose g l hl he hg hb eq using fun i => front (fs i) (le i) (bits i) (e i)
    obtain ⟨gs,len,scale,h,eval⟩ := ih l hl hb he
    refine ⟨first g::gs,by simp [len],?_,?_,?_⟩
    · exact (congrArg (0 + ·) scale).trans rfl
    · intro f hf
      exact (List.mem_cons.mp hf).elim (fun e => e ▸ bits_first g hg) (h f)
    · intro v i x
      change Layer.run (raw gs) (Layer.applyStep (first g).raw v) _ = _
      rw [eval,eq i]
      exact congrArg (fun u => Layer.run (raw (l i)) u x) (funext (run_first g v i))

end Stack

theorem pad_comp {X Y Z : Type} (j : Y → X) (inj : Function.Injective j)
    (k : Z → Y) (v : Z → K hm) : pad j (pad k v) = pad (j ∘ k) v := by
  funext x
  by_cases h : ∃ y, j y = x
  · obtain ⟨y,rfl⟩ := h
    rw [pad_image _ inj]
    simp only [pad,Function.comp_apply,inj.eq_iff]
  · have u : ¬ ∃ z, (j ∘ k) z = x := fun ⟨_,e⟩ => h ⟨_,e⟩
    rw [pad,dite_eq_right h,pad,dite_eq_right u]

theorem slice_inj {Y : I → Type} (i : I) :
    Function.Injective (Sigma.mk (β:=Y) i) := fun _ _ h => eq_of_heq (Sigma.mk.inj h).2

theorem run_slice {Y : I → Type}
    (fs : ∀ i, StepList hm (Y i) P) (g : StepList hm (Σ i,Y i) P)
    (e : ∀ v i x, Layer.run (raw g) v ⟨i,x⟩ = Layer.run (raw (fs i)) (fun y => v ⟨i,y⟩) x)
    (i : I) (y : Y i) :
    Layer.run (raw g) (@delta _ _ _ (fun a b => Classical.propDecidable (a = b)) ⟨i,y⟩) = pad (Sigma.mk i) (Layer.run (raw (fs i)) (delta y)) := by
  funext z
  obtain ⟨j,x⟩ := z
  rw [e]
  by_cases h : i = j
  · subst j
    rw [pad_image _ (slice_inj i)]
    exact congrArg (fun v => Layer.run (raw (fs i)) v x)
      (funext fun z => by simp [delta,(slice_inj (Y:=Y) i).eq_iff])
  · have hz (z : Y j) : (Sigma.mk i y : Σ k,Y k) ≠ ⟨j,z⟩ := fun f => h (congrArg Sigma.fst f)
    have miss : ¬ ∃ z : Y i, (Sigma.mk i z : Σ k,Y k) = ⟨j,x⟩ :=
      fun ⟨_,f⟩ => h (congrArg Sigma.fst f)
    rw [pad,dite_eq_right miss]
    simpa only [delta,hz,ite_false,Lean.Grind.Semiring.zero_mul] using
      (scale_run (raw (fs j)) (fun _ => 0) 0 x)

namespace Small
variable {X : Type} {Y Z : I → Type} {F : (Σ i,Y i) → X → K hm} {G : ∀ i, Z i → Y i → K hm}

theorem join (c : Small hm P B d F) (g : ∀ i, Small hm P B t (G i))
    (ys : ∀ i, List (Y i)) (nd : ∀ i, (ys i).Nodup) (all : ∀ i y, y ∈ ys i) :
    Small hm P B (d+t) (fun (z : Σ i,Z i) x =>
      total (ys z.1) (fun y => G z.1 z.2 y * F ⟨z.1,y⟩ x)) := by
  obtain ⟨c,hc⟩ := c
  choose h le using g
  obtain ⟨gs,len,scale,bits,run⟩ := Stack.parallel (fun i => (h i).fs)
    le (fun i => (h i).bits) (fun i => (h i).scale)
  let j := fun z : Σ i,Z i => (⟨z.1,(h z.1).entry z.2⟩ : Σ i,Y i)
  have inj : Function.Injective j := by
    rintro ⟨i,z⟩ ⟨l,w⟩ e
    obtain rfl : i = l := congrArg Sigma.fst e
    exact congrArg (Sigma.mk i) ((h i).inj (eq_of_heq (Sigma.mk.inj e).2))
  refine ⟨⟨c.entry ∘ j,c.inj.comp inj,gs.map (extend c.entry) ++ c.fs,?_,?_,?_⟩,?_⟩
  · intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (extend_bits _ _ bits f) (c.bits f)
  · simp only [exponent,List.map_append,List.sum_append,List.map_map,Function.comp_def,extend]
    exact (congrArg₂ (· + ·) scale c.scale).trans rfl
  · rintro ⟨i,z⟩ x
    change Layer.run (raw (gs.map (extend c.entry) ++ c.fs))
        (delta (c.entry ⟨i,(h i).entry z⟩)) x = _
    rw [Circuit.pad_delta _ c.inj,raw,List.map_append,Layer.run_append]
    change Layer.run (raw c.fs)
      (Layer.run (raw (gs.map (extend c.entry))) (pad c.entry (@delta _ _ _ (fun a b => Classical.propDecidable (a = b)) ⟨i,(h i).entry z⟩))) x = _
    rw [extend_run _ c.inj,run_slice _ _ run i,funext ((h i).correct z),pad_comp _ c.inj]
    exact (c.input (Sigma.mk i) (slice_inj _) (F':=fun y => F ⟨i,y⟩)
      (fun _ _ => rfl)).apply_sum (ys i) (nd i) (all i) (G i z) x
  · simp only [List.length_append,List.length_map,len]
    omega

theorem input {Y Z : Type} {F : Y → X → K hm} {G : Z → X → K hm}
    (c : Small hm P B d F) (j : Z → Y) (inj : Function.Injective j)
    (h : ∀ z x, F (j z) x = G z x) : Small hm P B d G := by
  obtain ⟨c,le⟩ := c
  exact ⟨c.input j inj h,le⟩

end Small
end
end ThinMatmul.IntegralAlgebra.VectorBranch
