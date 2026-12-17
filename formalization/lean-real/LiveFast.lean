import LiveCached
import LiveMaterialize

namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
variable {m n d s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}
    {rs : List Stamp} {ws : List (List Stamp)} {k : ℕ}

def cachedCut (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ)
    (hk : windows n l = ws.length+1) (eq : stamps n l = rs ++ ws.flatten) :
    Option (Certified hm n W q V) :=
  (once hm hn (cfg n z) W (jobs.length + ws.length + 1) rs ws q
    (eq ▸ provision s n l V hk)).map fun g =>
      ⟨⟨rectangle s n l V,rectangle_fits l,g.val⟩,g.property.1⟩

def cachedCrop (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) : Option (Certified hm n W q V) :=
  match cuts : sheets n l with
  | [] => none
  | rs :: ws =>
    cachedCut hm hn z W q V l (rs:=rs) (ws:=ws)
      (by rw [← sheets_length,cuts,List.length_cons])
      (by rw [← sheets_flat,cuts,List.flatten_cons])

def cachedRead (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) (H : ℕ) :
    Option (Certified hm n (returned jobs H V) q V) :=
  target_eq jobs H V ▸ cachedCrop hm hn z (target jobs H V) q V l

def fast (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) : Flow.Crop.Selector (K hm) :=
  fun {s H V F G _ _} q _ _ =>
    if hs : 0 < s then
      (cachedRead hm hn z q V (interval hs F G) H).map Subtype.val
    else none


theorem cachedCase (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) :
    cachedCrop hm hn z W q V l = attemptCrop hm hn z W q V l := by
  unfold cachedCrop attemptCrop
  split <;> split
  · rfl
  · rename_i a _ _ b
    rw [a] at b;contradiction
  · rename_i a b
    rw [a] at b;contradiction
  · rename_i a _ _ b
    rw [a] at b;cases b
    simp only [cachedCut,tryCut,once_eq]

theorem fast_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) :
    ∀ (q : Plan s jobs F G), ∀ {x : PackedBranch.Pools} (pos : 0 < H)
      (ok : Pooled jobs H V x), fast hm hn z q pos ok = select hm hn z q pos ok := by
  intro q x pos ok
  simp only [fast,select,cachedRead,readCrop,cachedCase]

def file (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : PackedBranch.Pools} (pos : 0 < H)
    (ok : Pooled jobs H V x) : Option (List Tape.Cell) :=
  let r := fast hm hn z q pos ok
  let t : Option (Flow.Crop (K hm) s (target jobs H V) q V) := (target_eq jobs H V).symm ▸ r
  (t.map fun c => book c.f).map Tape.encode

theorem file_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : PackedBranch.Pools} (pos : 0 < H)
    (ok : Pooled jobs H V x) : file hm hn z q pos ok = payload hm hn z q pos ok := by
  rw [file,fast_eq]
  rfl

/-- Use the materialized rank fans whenever a client asks for the
selector. This replacement changes only executable code. -/
@[csimp] theorem select_cached : @select = @fast := by
  funext m n hm hn z s H V F G jobs x q pos ok
  exact (fast_eq hm hn z q pos ok).symm

end ThinMatmul.LiveCap.Inventory
