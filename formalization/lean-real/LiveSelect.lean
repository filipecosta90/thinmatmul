import LiveSuccess
import RouteChoice

/-! Replay the actual jobs from the source and target powers of two.
Neither the existence of a window chart nor a site witness is a test. -/
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Pooled returned)
open PackedBranch.Parallel (Flow)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
variable {m n d s H : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}
    {rs : List Stamp} {ws : List (List Stamp)} {k : ℕ}

def rectangle (s n : ℕ) (l : List ℕ) (V : Dots) : Dots :=
  fun i => PackedPool.entry (V i) (footprint s n l)

theorem rectangle_fits : ∀ l, PackedBranch.Fits (rectangle s n l V) V :=
  fun _ _ => Nat.div_mul_le_self _ _

abbrev Auxiliary (s n : ℕ) (l : List ℕ) (V : Dots) (i : Fin 3) :=
  Fin (V i / footprint s n l) × Shared n s (windows n l)

/-- This is the same expression as start, generalized so no Site
or proof of a marked plan is needed to evaluate it. -/
def provision (s n : ℕ) (l : List ℕ) (V : Dots) (hk : windows n l = k+1) :
    Board s n k (stamps n l) (rectangle s n l V) := fun i =>
  let X := Auxiliary s n l V i
  let a : Numeral X :=
    (Numeral.fin (V i/footprint s n l)).prod (Numeral.banks n s (windows n l))
  let entry : X × Pending s n (windows n l) (stamps n l) ≃ Fin (rectangle s n l V i) :=
    (Equiv.prodAssoc ..).trans (pair (Equiv.refl _)
      ((Numeral.prod (Numeral.banks n s (windows n l))
        (Numeral.pending s n (windows n l) (stamps n l))).reindex (by
          rw [Numeral.card]; exact inventory_size s n l)))
  let eq := Equiv.cast (congrArg (fun m => Pending s n m (stamps n l)) hk.symm)
  let C := (Equiv.prodCongr (Equiv.refl X) (pop.symm.trans eq)).trans entry
  ⟨X,a,baseWidths n s,(Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)).trans C⟩

theorem provision_start (u : Site n d s jobs V) (hk : windows n u.chunk = k+1) :
    provision s n u.chunk V hk = start u hk := rfl

abbrev Certified (hm : 0 < m) (n : ℕ) (W : Dots) (q : Plan s jobs F G) (V : Dots) :=
  {c : Flow.Crop (K hm) s W q V // Routed.Ready n c.f}

def tryCut (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ)
    (hk : windows n l = ws.length+1) (eq : stamps n l = rs ++ ws.flatten) :
    Option (Certified hm n W q V) :=
  (attempt hm hn (cfg n z) W (jobs.length + ws.length + 1) rs ws q
    (eq ▸ provision s n l V hk)).map fun g =>
      ⟨⟨rectangle s n l V,rectangle_fits l,g.val⟩,g.property.1⟩

def attemptCrop (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) (W : Dots)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) : Option (Certified hm n W q V) :=
  match cuts : sheets n l with
  | [] => none
  | rs :: ws =>
    tryCut hm hn z W q V l (rs:=rs) (ws:=ws)
      (by rw [← sheets_length,cuts,List.length_cons])
      (by rw [← sheets_flat,cuts,List.flatten_cons])

def interval (hs : 0 < s) (F G : Shapes s) :=
  let i : Fin s := ⟨0,hs⟩
  let low := (G i).x.log2
  List.range' low ((F i).x.log2 - low)

theorem interval_eq (u : Site n d s jobs V) (mark : Marked (cfg n z) u.chunk q) :
    interval u.hs F G = u.chunk := by
  obtain ⟨b,e,_,src,dst,_⟩ := mark.clock
  unfold interval
  dsimp only
  rw [src,dst,Nat.log2_two_pow,Nat.log2_two_pow,Nat.add_sub_cancel_left]
  exact e.symm

/-- Compute the target lengths from job products, without constructing
a sample label vector or evaluating the classical prototype. -/
def target (jobs : List Job) (H : ℕ) (V : Dots) : Dots :=
  fun i => PackedPool.crop H (V i) (PackedBranch.inputs jobs i) (PackedBranch.outputs jobs i)

theorem target_eq (jobs : List Job) (H : ℕ) (V : Dots) : target jobs H V = returned jobs H V := by
  funext i
  rw [target,returned,PackedPool.result,(PackedBranch.events_spec jobs i).2.2.1,
    (PackedBranch.events_spec jobs i).2.2.2]

def readCrop (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) (H : ℕ) :
    Option (Certified hm n (returned jobs H V) q V) :=
  target_eq jobs H V ▸ attemptCrop hm hn z (target jobs H V) q V l

theorem readCrop_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) (V : Dots) (l : List ℕ) (H : ℕ) :
    readCrop hm hn z q V l H = attemptCrop hm hn z (returned jobs H V) q V l := by
  have aux (A B : Dots) (e : A = B) :
      (e ▸ attemptCrop hm hn z A q V l : Option (Certified hm n B q V)) =
        attemptCrop hm hn z B q V l := by cases e; rfl
  exact aux _ _ (target_eq jobs H V)

def select (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) : Flow.Crop.Selector (K hm) :=
  fun {s H V F G _ _} q _ _ =>
    if hs : 0 < s then
      (readCrop hm hn z q V (interval hs F G) H).map Subtype.val
    else none

theorem bounded (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive) :
    Routed.CropBounded n (select hm hn z) := by
  intro s H V F G jobs x q pos ok c eq
  simp only [select] at eq
  split at eq
  · obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp eq
    exact u.property
  contradiction

end ThinMatmul.LiveCap.Inventory
