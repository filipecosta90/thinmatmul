import VectorBranchMasked
import ChainStage
import ChainInsert

/-!
# From parallel masked readers to the reserved column grid

Initial wiring may fan out a coordinate into several tags. For
each tag and wire the remaining sparse operations stay on that
slice, so the number of layers is independent of the grid size.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open IntegralLayers (raw cleared exponent)
open PackedHistory (Batch History all)
open PackedRestriction (Slot Dot Tag Row Dimensions Wire insertRow)
open PackedReserve (Within)
open MultiState (Coord schedule schedule_nd)
open ChainRows (Stages BlockAddr Ports atPort Limit locate locate_at take_mem insert_eq insert_bit)
open BodyColumns (Grid)
open BodyColumns.Action (pad pad_image extend extend_bits extend_run)
open Panel (total)
noncomputable section
open Classical
variable {m P B n D H d C t k c base : ℕ} {hm : 0 < m} {a : Fin 3} {l : List Batch}
    {S X Y Z I : Type} {xs : List X} {ys : List Y} {zs : List Z} {s : Schedule S} {w : Limit}

theorem Loader.channels {act : I → X → (Z → K hm) → K hm}
    (dst : (Σ _ : I, On xs) ↪ S) (q : I → On zs → S)
    (g : ∀ i, Loader hm P B d xs zs (act i)) (budget : 1+d ≤ w.steps) :
    ∃ code : ChainRows.Program hm n D C P B s false w,
      ∀ (v : S → K hm) (data : I → Z → K hm),
        (∀ i z, v (q i z) = data i z.val) →
        ∀ i x, Layer.run (raw code.fs) v (dst ⟨i,x⟩) = act i x.val (data i) := by
  obtain ⟨gs,len,scale,bits,run⟩ := Stack.parallel (I:=I) (X:=fun _ => On xs)
    (fun i => (g i).fs) (fun i => (g i).len) (fun i => (g i).bits) (fun i => (g i).scale)
  let line := fun y => (locate dst y).bind fun r => ((g r.1).line r.2).map (q r.1)
  let W := ChainRows.Program.wire hm n D C P B s false line
  refine ⟨⟨W.fs ++ gs.map (extend dst),?_,?_,?_,fun h => by contradiction⟩,?_⟩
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
  · intro v data hv i x
    let val := fun r : Σ _ : I, On xs => ((g r.1).line r.2).elim 0 (fun z => data r.1 z.val)
    have eq : Layer.run (raw W.fs) v = pad dst val := by
      funext y
      change Layer.run (raw (Graded.wire hm n D C P s line).fs) v y = _
      rw [Graded.wire_eval]
      by_cases h : ∃ r, dst r = y
      · obtain ⟨r,rfl⟩ := h
        rw [pad_image _ dst.injective]
        simp only [line,locate_at,Option.bind_some,val]
        cases he : (g r.1).line r.2 with
        | none => rfl
        | some z => exact hv _ _
      · simp only [line,locate,pad,dite_eq_right h]; rfl
    change Layer.run (raw (W.fs ++ gs.map (extend dst))) v _ = _
    rw [show raw (W.fs ++ gs.map (extend dst)) = raw W.fs ++ raw (gs.map (extend dst))
        from List.map_append,Layer.run_append,eq,extend_run _ dst.injective,pad_image _ dst.injective,
      run]
    exact (g i).load (data i) x

variable {A L M R : Dimensions} {cap : Within t M R}
    {f : Slot → Wire M t → K hm} {J : Type} {js : List J}

theorem on_grid (dst : BlockAddr H xs js R t ↪ S) (q : Ports H zs S)
    (grid : Grid hm c k t A L M R cap a f)
    (stage : X → J → (Z → K hm) → Slot → K hm)
    (g : ∀ j ∈ js, ∀ z, Nonempty (Loader hm P B d xs zs
      (fun x data => grid.load (stage x j data) z))) (budget : 1+d ≤ w.steps) :
    Stages n D C P B s false w dst q grid stage := by
  let U := Fin H × On js × Wire R t
  let put : (Σ _ : U, On xs) ↪ S :=
    ⟨fun r => dst (r.1.1,r.2,r.1.2),by
      rintro ⟨⟨i,j⟩,x⟩ ⟨⟨i',j'⟩,x'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj (dst.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      rfl⟩
  let act := fun (i : U) (x : X) (data : Z → K hm) => grid.load (stage x i.2.1.val data) i.2.2
  have a := Loader.channels (n:=n) (D:=D) (C:=C) (s:=s) (act:=act)
    put (fun i z => q (i.1,z))
    (fun i => Classical.choice (g i.2.1.val i.2.1.property i.2.2)) budget
  obtain ⟨code,run⟩ := a
  refine ⟨code,?_⟩
  intro v data hv i x j z
  exact run v (fun r => data r.1) (fun r y => hv r.1 y.val y.property) (i,j,z) x

theorem Reading.loader {F : History l → Y → X → K hm}
    (g : Reading P B a xs ys F) (hb : 4 ≤ base) (nd : zs.Nodup)
    (grid : Grid hm c k t A L M R cap a f)
    (take : Z → History l × Y × Dot) (mem : ∀ z ∈ zs, (take z).2.1 ∈ ys)
    (eq : ∀ j : Tag l × Slot, ∀ u v,
      (insertRow base a (take u).1 (take u).2.2 j : K hm) ≠ 0 →
      (insertRow base a (take v).1 (take v).2.2 j : K hm) ≠ 0 →
      PackedHistory.numbers base PackedHistory.empty (take u).1 a =
        PackedHistory.numbers base PackedHistory.empty (take v).1 a ∧
      ((take u).1 = (take v).1 → (take u).2.1 = (take v).2.1 → u = v))
    (j : Tag l) (z : Wire R t) :
    Nonempty (Loader hm P B (depth l) xs zs (fun x data => grid.load
      (Body.staged base a j zs take (fun h y => F h y x) data) z)) := by
  let mark := fun y => grid.load (fun v => insertRow base a (take y).1 (take y).2.2 (j,v)) z
  have bit (y) : mark y = 0 ∨ mark y = 1 := by
    unfold mark BodyColumns.Grid.load
    split
    · exact insert_bit ..
    · exact .inl rfl
  have same (u v) (hu : mark u ≠ 0) (hv : mark v ≠ 0) :
      PackedHistory.numbers base PackedHistory.empty (take u).1 a =
        PackedHistory.numbers base PackedHistory.empty (take v).1 a ∧
      ((take u).1 = (take v).1 → (take u).2.1 = (take v).2.1 → u = v) := by
    unfold mark BodyColumns.Grid.load at hu hv
    split at hu
    · rename_i h
      rw [dite_eq_left h] at hv
      exact eq (j,h.choose) u v hu hv
    · contradiction
  have h := g.masked hb nd (fun z => (take z).1) (fun z => (take z).2.1) mem mark bit same
  have e : (fun x data => grid.load
      (Body.staged base a j zs take (fun h y => F h y x) data) z) =
      fun x data => total zs (fun y => F (take y).1 (take y).2.1 x * (mark y * data y)) := by
    funext x data
    unfold mark BodyColumns.Grid.load
    split
    · rfl
    · simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,
        Panel.total_zero]
  rw [e]
  exact h


theorem Reading.stages {I h u v : ℕ} {cs : Fin h → ℕ}
    {F : History l → Coord I u v h → X → K hm}
    (g : Reading P B a xs (schedule I u v cs) F) (hb : 4 ≤ base)
    (grid : Grid hm c k t A L M R cap a f)
    (left right : List Row) (hl : left.Nodup) (hr : right.Nodup)
    (budget : 1+depth l ≤ w.steps)
    (dst : BlockAddr H xs (PackedRestriction.tags base l) R t ↪ S)
    (q : Ports H (schedule (I*(all l).length) (u*left.length) (v*right.length) cs) S) :
    Stages n D C P B s false w dst q grid (fun x j =>
      Body.staged base a j (schedule (I*(all l).length) (u*left.length) (v*right.length) cs)
        (PackedBranch.unpack l left right) (fun h y => F h y x)) := by
  apply on_grid dst q grid _ _ budget
  intro j _ z
  exact g.loader hb (schedule_nd ..) grid (PackedBranch.unpack l left right)
    (take_mem l left right cs) (insert_eq l left right hl hr base a) j z

end
end ThinMatmul.IntegralAlgebra.VectorBranch
