import WindowMask
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 920000
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch
open IntegralLayers (raw cleared exponent)
open PackedHistory (Batch History all)
open PackedRestriction (Slot Dot Tag Row Dimensions insertRow)
open PackedReserve (Within)
open MultiState (Coord schedule schedule_nd)
open ChainRows (Stages BlockAddr Ports atPort Limit locate locate_at take_mem insert_eq insert_bit)
open BodyColumns (Grid)
open BodyColumns.Action (pad pad_image extend extend_bits extend_run)
open Panel (total)

variable {m P B n D H d C t k c base : ℕ} {hm : 0 < m} {a : Fin 3} {l : List Batch}
    {S X Y Z I : Type} {xs : List X} {ys : List Y} {zs : List Z} {s : Schedule S} {w : Limit}

@[macro_inline] def Loader.channels [DecidableEq S] (items : List I) (cover : ∀ i, i ∈ items) {act : I → X → (Z → K hm) → K hm}
    (dst : (Σ _ : I, On xs) ↪ S) (q : I → On zs → S)
    (g : ∀ i, Loader hm P B d xs zs (act i)) (budget : 1+d ≤ w.steps) :
    {code : ChainRows.Program hm n D C P B s false w //
      ∀ (v : S → K hm) (data : I → Z → K hm),
        (∀ i z, v (q i z) = data i z.val) →
        ∀ i x, Layer.run (raw code.fs) v (dst ⟨i,x⟩) = act i x.val (data i)} := by
  obtain ⟨gs,len,scale,bits,run⟩ := parallel (I:=I) (X:=fun _ => On xs)
    (fun i => (g i).val.fs) (fun i => (g i).val.len) (fun i => (g i).val.bits) (fun i => (g i).val.scale)
  let us := items.flatMap fun i => xs.attach.map (fun x => (⟨i,x⟩ : Σ _ : I, On xs))
  have hu : ∀ i : Σ _ : I, On xs, i ∈ us := fun i => List.mem_flatMap.mpr ⟨i.1,cover _,List.mem_map.mpr
    ⟨i.2,List.mem_attach _ _,rfl⟩⟩
  have found := probe_locate us hu dst
  have eq : enlarge (P:=P) (hm:=hm) dst (probe us dst) = extend dst := enlarge_eq dst _ found
  let line := fun y => (probe us dst y).bind fun r => ((g r.1).val.line r.2).map (q r.1)
  let W := ChainRows.Program.wire hm n D C P B s false line
  refine ⟨⟨W.fs ++ gs.map (enlarge dst (probe us dst)),?_,?_,?_,fun h => by contradiction⟩,?_⟩
  all_goals simp only [eq]
  · rw [List.length_append,List.length_map,len]
    exact Nat.le_trans (Nat.add_le_add_right W.depth _) budget
  · have e : exponent (gs.map (extend dst)) = 0 := by
      simpa only [exponent,List.map_map,Function.comp_def,extend] using scale
    rw [show exponent (W.fs ++ gs.map (extend dst)) =
        exponent W.fs + exponent (gs.map (extend dst)) by simp [exponent],e]
    exact Nat.zero_le _
  · intro f hf
    rw [cleared,List.map_append] at hf
    exact (List.mem_append.mp hf).elim (W.bits f) (extend_bits _ _ bits f)
  · classical
    intro v data hv i x
    let val := fun r : Σ _ : I, On xs => ((g r.1).val.line r.2).elim 0 (fun z => data r.1 z.val)
    have eq : Layer.run (raw W.fs) v = pad dst val := by
      funext y
      change Layer.run (raw (Graded.wire hm n D C P s line).fs) v y = _
      rw [Graded.wire_eval]
      by_cases h : ∃ r, dst r = y
      · obtain ⟨r,rfl⟩ := h
        rw [pad_image _ dst.injective]
        simp only [line,found,locate_at,Option.bind_some,val]
        cases he : (g r.1).val.line r.2 with
        | none => rfl
        | some z => exact hv _ _
      · simp only [line,found,locate,pad,dite_eq_right h]; rfl
    change Layer.run (raw (W.fs ++ gs.map (extend dst))) v _ = _
    rw [show raw (W.fs ++ gs.map (extend dst)) = raw W.fs ++ raw (gs.map (extend dst))
        from List.map_append,Layer.run_append,eq,extend_run _ dst.injective,pad_image _ dst.injective]
    erw [run]
    exact (g i).property (data i) x


end ThinMatmul.IntegralAlgebra.Recover
