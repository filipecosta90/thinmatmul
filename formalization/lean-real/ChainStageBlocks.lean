import ChainStagePrefix
import VectorBranchPlan

/-! A complete group reduces to its individual pooled blocks, with
the earlier choices treated as immutable passive indices. Space for
those choices follows from coordinate counting in the direct reader,
independently of the basis used by the graded reader. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On)
open PackedHistory (History Batch)
open PackedBranch (Group Job Plan Pools Pooled Shapes Dots config returned batches finalDots)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open MultiTensor (delta)
open scoped Classical
noncomputable section
variable {m n D C P B t H I : ℕ} {hm : 0 < m} {l : List Job} {bs : List (List Job)}
  {A S X : Type} {xs : List X} {s : Schedule S} {x : Pools}
  {F G U : Shapes t} {V : Dots}

theorem identity [DecidableEq X] (nd : xs.Nodup) :
    Parallel n D C P B s wiring xs xs (l:=[]) (fun _ y x => (delta y x : K hm)) := by
  intro A p _ dst
  let src : Cells (reserved n D) (More p) xs ↪ S := {
    toFun z := dst (z.1,z.2.1.1,z.2.2)
    inj' := by
      rintro ⟨i,⟨j,w⟩,x⟩ ⟨i',⟨j',w'⟩,x'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj (dst.injective e)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain rfl : w = w' := Subtype.ext (by cases w.val; cases w'.val; rfl)
      rfl }
  refine ⟨src,Program.wire hm n D C P B s true some,?_⟩
  intro data i j w v hv x
  change Layer.run (raw (Graded.wire hm n D C P s some).fs) data _ = _
  rw [Graded.wire_eval]
  exact (hv w x).trans ((ite_eq_left rfl).trans
    (MultiTerminal.reverse_pick _ nd _ x.2 v).symm)

theorem block_room (hm : 0 < m) (q : Plan t l F G) (I : ℕ) (pos : 0 < H)
    (ok : Pooled l H V x) :
    Room (l.map Job.batch) ((config I V F).tensor (K hm)).xs
      ((config I (returned l H V) G).tensor (K hm)).xs := by
  let cost := fun j : Job => (j.p+1)*(j.b+j.r+j.a)+2*(j.p+1)
  let M := (l.map cost).sum
  have fit : ∀ j ∈ l, VectorBranch.Oriented.Acceptable M M j := by
    intro j hj
    have h : cost j ≤ M := List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f:=cost) hj)
    dsimp only [cost] at h
    have := Nat.lt_two_pow_self (n:=M)
    exact ⟨Or.inl (by omega),by omega⟩
  exact Room.of_reading (VectorBranch.Compiled.pool (hm:=hm) q fit I pos ok).1

def Block (n D C P B : ℕ) (s : Schedule S) (fee : List Job → Limit)
    (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H) (q : Plan t l F G)
    (ok : Pooled l H V x) : Prop :=
  Parallel n D C P B s (fee l) ((config I V F).tensor (K hm)).xs
    ((config I (returned l H V) G).tensor (K hm)).xs
    (fun w => ((reader.block q I pos ok).run w).maps.left)

def Blocks (n D C P B : ℕ) (s : Schedule S) (fee : List Job → Limit)
    (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H) :
    {bs : List (List Job)} → {V : Dots} → {F G : Shapes t} → Group t H bs V F G → Prop
  | _,_,_,_,.done => True
  | _,_,_,_,.step q _ ok tail =>
    Block n D C P B s fee reader I pos q ok ∧ Blocks n D C P B s fee reader I pos tail

def bill (fee : List Job → Limit) (bs : List (List Job)) :=
  bs.foldr (fun l a => fee l + a) wiring

theorem Blocks.group {fee : List Job → Limit} {reader : Group.Reader (K hm)}
    {pos : 0 < H} {g : Group t H bs V F G}
    (ok : Blocks n D C P B s fee reader I pos g) :
    Parallel n D C P B s (bill fee bs) ((config I V F).tensor (K hm)).xs
      ((config I (finalDots H bs V) G).tensor (K hm)).xs
      (fun w => ((g.read (K hm) reader I pos).run w).maps.left) := by
  induction g with
  | done =>
    rw [Group.read]
    exact identity (MultiState.Config.distinct _).1
  | step q x h tail ih =>
    rw [Group.read]
    rw [Blocks] at ok
    exact Parallel.append ok.1 (ih ok.2) (block_room hm q I pos h)

end
end ThinMatmul.ChainRows.Prefix
