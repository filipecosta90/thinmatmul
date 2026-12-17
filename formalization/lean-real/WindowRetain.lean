import WindowParallel
import WindowAssemble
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

variable {T : Type} {ts : List T}
  {F : History l → Y → X → K hm} {G : History l → Y → T → K hm}

/-- Every slot not mapped by the retained embedding is explicitly cleared. -/
@[macro_inline] def RunsParallel.pad [DecidableEq S] (e : On ts ↪ On xs)
    (eq : ∀ w (y : On ys) (x : On ts), G w y.val x.val = F w y.val (e x).val)
    (off : ∀ w (y : On ys) (x : On xs), (∀ z, e z ≠ x) → F w y.val x.val = 0)
    (h : RunsParallel n D C P B s u ts ys G) :
    RunsParallel n D C P B s (wiring+u) xs ys F := by
  intro A _ sa nd p layout dst
  let a := (includeCells e).trans dst
  let z := h A sa nd p ((includeCells e).trans layout) a
  let src := z.1
  let g := z.2.val
  let cells := (Schedule.fin (reserved n D)).pair (sa.pair (keys ts))
  let mask := fun k => (Ribbon.find cells a k).map (fun _ => k)
  let wire := Ribbon.wire hm P mask
  refine ⟨src,wire.seq g,(Ribbon.wire_rated _).seq z.2.property.1,?_⟩
  intro data i j w v load x
  rw [show raw (wire.seq g).fs = raw g.fs ++ raw wire.fs from List.map_append,Layer.run_append]
  change Layer.run (raw (Graded.wire hm n D C P s mask).fs) _ _ = _
  rw [Graded.wire_eval]
  by_cases hx : ∃ t, e t = x
  · obtain ⟨t,rfl⟩ := hx
    change (mask (a (i,j,t))).elim _ _ = _
    simp only [mask,Ribbon.find_eq,locate_at,Option.map_some]
    refine (z.2.property.2 data i j w v load t).trans (total_congr _ ?_)
    intro y hy
    exact congrArg (v y * ·) (eq w.val ⟨y,hy⟩ t)
  · have ne : locate a (dst (i,j,x)) = none := by
      cases test : locate a (dst (i,j,x)) with
      | none => rfl
      | some k =>
        have eq := dst.injective (locate_some a _ k test)
        exact False.elim (hx ⟨k.2.2,congrArg (fun z => z.2.2) eq⟩)
    simp only [mask,Ribbon.find_eq,ne,Option.map_none]
    refine Eq.trans (Panel.total_zero ys).symm (total_congr _ ?_)
    intro y hy
    rw [off w.val ⟨y,hy⟩ x (fun z h => hx ⟨z,h⟩),Lean.Grind.Semiring.mul_zero]

namespace Machine.Space
open PackedBranch (Group Plan Shapes Job Dots Pooled Pools config returned)
variable {t H I : ℕ} {jobs : List Job} {U V : Shapes t} {x : Pools} {d : Dots}
private theorem budget_pad (hn : 513 ≤ n) (j : List Job) :
    let u := wiring + blockLimit n 38 []
    let v := blockLimit n 39 j
    u.steps ≤ v.steps ∧ u.grade ≤ v.grade ∧ u.power ≤ v.power := by
  have p : 0 < n^38 := Nat.pow_pos (by omega)
  have h := Nat.mul_le_mul_left (n^38) (show 2 ≤ n by omega)
  have := Population.ell_pos n
  change 1 + n^38 ≤ n^39 ∧ 1 + 38*Population.ell n ≤ 39*Population.ell n ∧ 0+0 ≤ 0
  rw [show n^39 = n^38*n from pow_succ n 38]
  omega



@[macro_inline] def activeBlock [DecidableEq S] {reader : Group.Reader (K hm)} {pos : 0 < H}
    {q : Plan t jobs U V} {ok : Pooled jobs H d x}
    {G : History (jobs.map Job.batch) → MultiState.Coord I (returned jobs H d 2) (returned jobs H d 1) t → T → K hm}
    (e : On ts ↪ On ((config I d U).tensor (K hm)).xs)
    (eq : ∀ w (y : On ((config I (returned jobs H d) V).tensor (K hm)).xs) (z : On ts),
      G w y.val z.val = ((reader.block q I pos ok).run w).maps.left y.val (e z).val)
    (off : ∀ w (y : On ((config I (returned jobs H d) V).tensor (K hm)).xs)
      (x : On ((config I d U).tensor (K hm)).xs), (∀ z, e z ≠ x) →
      ((reader.block q I pos ok).run w).maps.left y.val x.val = 0)
    (h : RunsParallel n D 7 P (n^29) s (blockLimit n 38 []) ts
      ((config I (returned jobs H d) V).tensor (K hm)).xs G)
    (hn : 513 ≤ n) : RunsBlock n D 7 P (n^29) s (blockLimit n 39) reader I pos q ok := by
  intro A _ sa nd p layout dst
  let z := RunsParallel.pad e eq off h A sa nd p layout dst
  obtain ⟨depth,cost,power⟩ := budget_pad hn jobs
  let code := z.2.val
  have a := z.2.property.1
  refine ⟨z.1,code,⟨a.depth.trans depth,a.power.trans power,a.bits,?_⟩,z.2.property.2⟩
  intro yes
  obtain ⟨q,hq,hg,le⟩ := a.grade yes
  exact ⟨q,hq,hg,le.trans cost⟩

end Machine.Space
end ThinMatmul.ChainRows.Prefix
