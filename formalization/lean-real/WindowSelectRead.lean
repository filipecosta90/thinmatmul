import WindowSelectPrice

/-! Recover the interval from its two root exponents and perform a
single cached sweep. The closed price on any successful computation
equals the sum obtained during the dependent recursion. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open Adaptive (cfg)
variable {m n d s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}
    {rs : List Stamp} {ws : List (List Stamp)}

def cut (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ)
    (hk : windows n l = ws.length+1) (eq : stamps n l = rs ++ ws.flatten) :
    Option (Certified hm n W q V) × ℕ :=
  let t := sweep hm hn (cfg n z) W (jobs.length + ws.length + 1) rs ws q
    (eq ▸ provision s n l V hk)
  (t.1.map (fun g => ⟨⟨rectangle s n l V,rectangle_fits l,g.val⟩,g.property.1⟩),t.2)

def sheetSweep (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) :
    Option (Certified hm n W q V) × ℕ :=
  match cuts : sheets n l with
  | [] => (none,1)
  | rs :: ws =>
    cut hm hn z W q V l (rs:=rs) (ws:=ws)
      (by rw [← sheets_length,cuts,List.length_cons])
      (by rw [← sheets_flat,cuts,List.flatten_cons])

def charge (s : ℕ) (jobs : List Job) : List (List Stamp) → ℕ
  | [] => 1
  | rs::ws => amount s (jobs.length+ws.length+1) rs ws jobs

theorem sheetSweep_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) :
    let out := sheetSweep hm hn z W q V l
    out.1 = cachedCrop hm hn z W q V l ∧
      (out.1.isSome → out.2 = charge s jobs (sheets n l)) := by
  unfold sheetSweep cachedCrop
  split <;> split
  · exact ⟨rfl,by intros; contradiction⟩
  · rename_i a _ _ b
    rw [a] at b;contradiction
  · rename_i a b
    rw [a] at b;contradiction
  · rename_i a _ _ b
    rw [a] at b; cases b
    constructor
    · simp only [cut,cachedCut,sweep_eq]
    · intro h
      simp only [cut,Option.isSome_map] at h
      conv => rhs; rw [a,charge]
      exact cost_eq _ _ _ _ _ _ _ _ _ h

/-- The only change of index here replaces the symbolic target
lengths by ordinary integer products. -/
def read (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) (H : ℕ) :
    Option (Certified hm n (returned jobs H V) q V) × ℕ :=
  target_eq jobs H V ▸ sheetSweep hm hn z (target jobs H V) q V l

theorem read_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) (H : ℕ) :
    read hm hn z q V l H = sheetSweep hm hn z (returned jobs H V) q V l := by
  have aux (A B : Dots) (e : A = B) :
      (e ▸ sheetSweep hm hn z A q V l : Option (Certified hm n B q V) × ℕ) =
        sheetSweep hm hn z B q V l := by cases e; rfl
  exact aux _ _ (target_eq jobs H V)

/-- Initial root reads, sheet partition, and the three source and
target products. This is a fixed-width arithmetic charge, with one
position probe for each power factor. -/
def setup (s n : ℕ) (jobs : List Job) (l : List ℕ) :=
  64*(1+n+l.length+jobs.length)*(s+1)*(n+1)

def choose (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (H : ℕ) :
    Option (Flow.Crop (K hm) s (returned jobs H V) q V) × ℕ :=
  if hs : 0 < s then
    let l := interval hs F G
    let p := read hm hn z q V l H
    (p.1.map Subtype.val,setup s n jobs l + p.2)
  else (none,1)

theorem choose_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    (choose hm hn z q V H).1 = select hm hn z q pos ok := by
  simp only [choose,select]
  split
  · rw [read_eq,readCrop_eq]
    exact congrArg (Option.map Subtype.val) ((sheetSweep_eq ..).1.trans (cachedCase ..))
  · rfl

theorem choose_price (hm : 0 < m) (u : Site n d s jobs V)
    (mark : Marked (cfg n z) u.chunk q) (H : ℕ)
    (hit : (choose hm u.hn z q V H).1.isSome) :
    (choose hm u.hn z q V H).2 = setup s n jobs u.chunk + charge s jobs (sheets n u.chunk) := by
  rw [choose,dite_eq_left u.hs,interval_eq u mark] at hit ⊢
  simp only [read_eq,Option.isSome_map] at hit ⊢
  exact congrArg (setup s n jobs u.chunk + ·) ((sheetSweep_eq ..).2 hit)

end ThinMatmul.LiveCap.Inventory.Meter
