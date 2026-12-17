import ResidueFinishXIndex

/-! Flattened edge data for an actual packet. The two-dimensional header
records the exact row lengths so repeated sources remain distinguishable. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 6300
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
open BudgetTransfer.AlgebraDots
variable {M P : ℕ} {hm : 0 < M} {S : Type}

def print (hm : 0 < M) (H : ℕ) (fs : Moves M S) (rs : List S) (f : S → List ℕ) :=
  let book := rs.map f
  let table := fs.map fun u => rs.map u
  let header := table.map fun s => s.map List.length
  let ys := table.flatten.flatten
  let cs := batch hm (M*(3*H)) (ys.map Prod.snd)
  (header,((ys.map Prod.fst).zip cs).map fun u => ((seek (f u.1) book).1,u.2))

def oracle [DecidableEq S] (gs : StepList hm S P) (rs : List S) :=
  ((IntegralLayers.cleared gs).map (fun g => rs.map fun s => (edges (g s)).length),
   (expected gs rs).map fun u => (rs.idxOf u.1,coordinates (tower M).D u.2))

private theorem flatten (fs : Moves M S) (rs : List S) :
    (fs.map fun f => rs.map f).flatten.flatten = selected fs rs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_append,ih]
    simp [selected,List.flatMap_def]

theorem header_eq {H : ℕ} {fs : Moves M S} {gs : StepList hm S P}
    (ok : Emits hm H fs gs) (rs : List S) :
    (fs.map (fun f => rs.map f)).map (fun s => s.map List.length) =
      (IntegralLayers.cleared gs).map (fun g => rs.map fun s => (edges (g s)).length) := by
  unfold Emits at ok
  generalize IntegralLayers.cleared gs = ys at *
  induction ok with
  | nil => rfl
  | cons e _ ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,ih,List.map_map]
    have w : ∀ i, List.length _ = _ := fun i => (e i).length_eq
    rw [show (List.length ∘ _) = _ from funext w]

theorem print_eq [DecidableEq S] {H : ℕ} {fs : Moves M S} {gs : StepList hm S P}
    (ok : Emits hm H fs gs) (rs : List S) {f : S → List ℕ} (hf : Function.Injective f) :
    print hm H fs rs f = oracle gs rs := by
  have v := (ok.evaluate rs).1
  unfold values at v
  simp only [print,oracle,header_eq ok,flatten,v,List.map_map,Function.comp_def,seek_first hf]

def pack (hm : 0 < M) (h w t : ℕ) (xs : List (Part M)) :=
  print hm (h+t) (full hm h w t xs) (schedule hm h xs).entries (code hm h xs)

theorem pack_eq (h w t : ℕ) (xs : List (Part M)) (l : Axes hm)
    [DecidableEq (SpareCopies.cells (h+1) l)]
    (u : Initial.Replay.Decisions l) (el : axes hm xs = l)
    {gs : StepList hm (SpareCopies.cells (h+1) l) P}
    (ok : Emits hm (h+t) (program h u ++ [normal M w t]) gs) :
    pack hm h w t xs = oracle gs (Layer.Layout.cellSchedule h l).entries := by
  subst l
  have e : Emits hm (h+t) (full hm h w t xs) gs := by
    rw [full,body_eq hm _ _ u]
    exact ok
  rw [pack,print_eq e _ (code_injective hm h xs),schedule_eq]
end ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric
