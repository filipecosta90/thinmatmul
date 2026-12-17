import WindowParallel
import WindowReading
import WindowAssemble
import Mathlib.Data.List.Perm.Subperm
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

open Recover (selectedList selected_full fixedDec)
open PackedHistory (all mem_all)

def choices (x : History l) : Schedule (Selected 0 x) :=
  letI : DecidablePred (Fixed 0 x) := fixedDec _ _
  ⟨selectedList _ (all l),selected_full _ _ mem_all⟩

def sigmaSchedule (sa : Schedule A) {D : A → Type} (sb : ∀ a, Schedule (D a)) :
    Schedule (Σ a, D a) where
  entries := sa.entries.flatMap fun a => (sb a).entries.map (Sigma.mk a)
  covers
  | ⟨a,b⟩ => List.mem_flatMap.mpr ⟨a,sa.covers _,List.mem_map.mpr ⟨b,(sb a).covers b,rfl⟩⟩

def collect (xs : Schedule X) [DecidableEq X] : Schedule X :=
  ⟨xs.entries.dedup, fun x => List.mem_dedup.mpr (xs.covers x)⟩

theorem collect_nd (xs : Schedule X) [DecidableEq X] :
    (collect xs).entries.Nodup := List.nodup_dedup _

def more (p : A → History l) (sa : Schedule A) : Schedule (More p) :=
  sigmaSchedule sa (fun i => choices (p i))

/-- Serialize the outputs of an intermediate stage by first occurrence.
Only the cardinality bound uses the existential embedding. -/
def serial [DecidableEq X] [DecidableEq Y] (sx : Schedule X) (sy : Schedule Y)
    (ok : Nonempty (X ↪ Y)) : X ↪ Y := by
  let l := (collect sx).entries
  let r := (collect sy).entries
  have h : l.length ≤ r.length := by
    obtain ⟨e⟩ := ok
    have nd : (l.map e).Nodup := (collect_nd sx).map e.injective
    have sub : (l.map e) ⊆ r := fun {x} _ => (collect sy).covers x
    simpa only [List.length_map] using (nd.subperm sub).length_le
  let i := fun x => l.idxOf x
  have hi (x : X) : i x < r.length :=
    (List.idxOf_lt_length_of_mem ((collect sx).covers x)).trans_le h
  refine ⟨fun x => r[i x]'(hi x),?_⟩
  intro x y e
  have hxy : i x = i y :=
    (collect_nd sy).getElem_inj_iff.mp e
  have hx : l[i x]? = some x :=
    (List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ((collect sx).covers x))).trans
      (congrArg some (List.idxOf_get _))
  have hy : l[i y]? = some y :=
    (List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ((collect sx).covers y))).trans
      (congrArg some (List.idxOf_get _))
  exact Option.some.inj (hx.symm.trans ((congrArg (fun j => l[j]?) hxy).trans hy))

def liftRooms [DecidableEq X] [DecidableEq Y] (ok : Room l xs ys) (p : A → History l)
    (src : Cells d A xs ↪ S) : Cells d (More p) ys ↪ S :=
  let j := fun a => serial (sigmaSchedule (choices (p a)) (fun _ => keys ys)) (keys xs) (ok _)
  { toFun := fun z => src (z.1,z.2.1.1,j _ ⟨z.2.1.2,z.2.2⟩)
    inj' := by
      rintro ⟨i,⟨b,w⟩,x⟩ ⟨i',⟨b',w'⟩,x'⟩ e
      obtain ⟨rfl,h⟩ := Prod.mk.inj (src.injective e)
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      have eq := (j b).injective h
      obtain rfl : w = w' := congrArg Sigma.fst eq
      obtain rfl : x = x' := congrArg (fun t => t.2) eq
      rfl }

end ThinMatmul.ChainRows.Prefix
