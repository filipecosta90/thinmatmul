import WindowQuery
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_cut cut_inj)
open PackedHistory (History Batch)
open PackedBranch (cut)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
variable {m n D C P B d : ℕ} {hm : 0 < m} {l r : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u v : Limit}

open MultiTensor (delta)
open Panel (total_zero)
open Lean.Grind (Semiring CommSemiring)
open scoped Classical
set_option maxHeartbeats 900000 in
@[macro_inline] def RunsParallel.feed [DecidableEq Y] [DecidableEq S] [DecidableEq A]
    (sa : Schedule A) (ds : sa.entries.Nodup) {F : History l → Y → X → K hm}
    (hf : RunsParallel n D C P B s u xs ys F) (nd : ys.Nodup) (nz : zs.Nodup)
    (room : Cells (padded n D) A xs ↪ S) (dst : Cells (reserved n D) A xs ↪ S)
    (q : Cells (reserved n D) A zs → S)
    (w : A → Mask hm l ys zs) (u' : A → Query Y Z l) (correct : ∀ j, (u' j).Correct (w j)) :
    {code : Ribbon hm S P // code.Rated n D C B s true (u+wiring) ∧
      ∀ (v : S → K hm) (data : Fin (reserved n D) → A → Z → K hm),
        (∀ i j z, v (q (i,j,z)) = data i j z.val) →
        ∀ i j x, Layer.run (raw code.fs) v (dst (i,j,x)) =
          total zs (fun z => F ((w j).hist z) ((w j).addr z) x.val * ((w j).mark z * data i j z))} := by
  let p := fun j => (u' j).rank zs
  let v := hf A sa ds p room dst
  let src := v.1
  let g := v.2.val
  have ok := v.2.property.2
  let cells := (Schedule.fin (reserved n D)).pair ((more p sa).pair (keys ys))
  let req := fun y => (Ribbon.find cells src y).bind (fun t =>
    ((u' t.2.1.1).query zs t.2.1.2 t.2.2).map (fun z => (t.1,t.2.1.1,z)))
  let line := fun y => (req y).map q
  let W := Ribbon.wire hm P line
  refine ⟨g.seq W,v.2.property.1.seq (Ribbon.wire_rated _),?_⟩
  intro v data hv i j x
  let U := fun (z : Z) (y : S) => (req y).elim (0 : K hm)
    (fun t => if t.2.2.val = z then data t.1 t.2.1 z else 0)
  have loaded : Layer.run (raw W.fs) v = fun y => total zs (fun z => U z y) := by
    funext y
    change Layer.run (raw (Graded.wire hm n D C P s line).fs) v y = _
    rw [Graded.wire_eval]
    cases e : req y with
    | none => simp only [line,e,Option.map_none,Option.elim_none,U,total_zero]
    | some t =>
      obtain ⟨b,j,z⟩ := t
      simp only [line,e,Option.map_some,Option.elim_some,U,hv]
      refine Eq.trans ((Panel.total_delta zs nz z.val (data b j z.val)).trans
        (ite_eq_left z.property)).symm ?_
      apply total_congr
      intro a _
      split
      · rename_i he
        rw [he]
      · rfl
  rw [show raw (g.seq W).fs = raw W.fs ++ raw g.fs from List.map_append,
    Layer.run_append,loaded,Initial.run_total]
  apply total_congr
  intro z hz
  let addr := (w j).addr z
  let value := (w j).mark z * data i j z
  refine (ok (U z) i j (Query.chosen (correct j) z hz) (fun y => delta addr y * value) ?_ x).trans
    (Query.pulse_output (correct j) nd F x.val z hz (data i j z))
  intro r y
  refine Eq.trans ?_ (Query.pulse_at (correct j) z hz (data i j z) r y)
  simp only [U,req,src,Ribbon.find_eq,locate_at,Option.bind_some,Mask.pulse]
  cases (u' j).query zs r y <;> rfl

end ThinMatmul.ChainRows.Prefix
