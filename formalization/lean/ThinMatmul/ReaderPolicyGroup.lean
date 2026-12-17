import ThinMatmul.ReaderPolicyGroupWire

/-!
# A packed group feeding the window cache

At a fixed residue tag and convolution position, read the true
unpadded history and dot addresses. In every tensor factor this is a
single source or zero. The output is the power of the map summing
the original history contributions. The proof allows arbitrary
inputs to that tensor power.
-/
namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open Lean.Grind Std BlockVariance BlockVariance.Reader WindowPower
open SpareCopies PackedHistory
open PackedRestriction (Tag Slot Dot Dimensions)
open PackedBranch (Group Job Dots Shapes batches)
open WindowShear (Cells)
open Layer WeightedScan GradedMoments
attribute [local instance] Semiring.natCast
noncomputable section
universe u v
variable {K : Type u} [CommRing K] {N d b k s B H : Nat}
    {V : Dots} {blocks : List (List Job)} {F G : Shapes s} {bs : List Batch}
    (w : Budget K N d b k) (p : Padding (batches blocks) bs)
    (g : Group s H blocks V F G) (a : Fin 3) (u : Tag (batches blocks) × Slot)

def atSlot (B : Nat) : Budget K N d b k where
  bands := w.bands
  hn := w.hn
  hr := w.hr
  hd := w.hd
  hk := w.hk
  short := w.short
  ps := w.ps
  len := w.len
  setup := PackedLink.atSlot w.setup B (p.policy g.policy) a u.2
  timed := w.timed

abbrev Source (blocks : List (List Job)) (h : Nat) :=
  addresses h (SpareCopies.digits (Stage.axis w.readers)) ×
    History (batches blocks) × Dot × Space w.readers

variable (n : Nat) (L : Dimensions) (h : Nat)

def load (B : Nat) (x : Vec K (w.Source blocks h)) : Vec K (Cells h (roots w.readers)) :=
  fun z =>
    let j := unpack h (Stage.axis w.readers) z
    p.input w.setup g a u n L (fun v r y => x (j.1,v,r,y)) B j.2

def output (B : Nat) (x : Vec K (w.Source blocks h)) : Vec K (Cells h (roots w.readers)) :=
  fun z =>
    let j := unpack h (Stage.axis w.readers) z
    let data := fun v r y => x (j.1,v,r,y)
    let S := (w.atSlot p g a u B).setup
    Panel.total (all (batches blocks)) fun v =>
      S.branch (p.lift v) (p.vector w.setup g a u n L data B v) j.2

theorem load_selects (hb : 4 ≤ B) : Selects (w.load p g a u n L h B) := by
  intro z
  let j := unpack h (Stage.axis w.readers) z
  rcases p.selection w.setup g a u n L hb j.2 with zero | ⟨v,r,_,hit⟩
  · exact .inl fun x => zero (fun v r y => x (j.1,v,r,y))
  · exact .inr ⟨(j.1,v,r,j.2),fun x => hit (fun v r y => x (j.1,v,r,y))⟩

theorem read_load (B : Nat) (x : Vec K (w.Source blocks h))
    (j : addresses h (SpareCopies.digits (Stage.axis w.readers))) :
    readCopy h (Stage.axis w.readers) j (w.load p g a u n L h B x) =
      p.input w.setup g a u n L (fun v r y => x (j,v,r,y)) B := by
  funext z
  change w.load p g a u n L h B x (position h (Stage.axis w.readers) j z) = _
  rw [load,unpack_position]

theorem keep_load (hb : 4 ≤ B) :
    let S := (w.atSlot p g a u B).setup
    perCopy h (Stage.axis w.readers) S.keep ∘ w.load p g a u n L h B =
      w.load p g a u n L h B := by
  funext x z
  let j := unpack h (Stage.axis w.readers) z
  let data := fun v r y => x (j.1,v,r,y)
  have hs := p.stage w.setup g a u n L data hb (w.atSlot p g a u B).cuts
  change (w.atSlot p g a u B).setup.keep (readCopy h (Stage.axis w.readers) j.1
    (w.load p g a u n L h B x)) j.2 = _
  rw [w.read_load]
  exact congrFun hs.1 j.2

theorem sum_load (hb : 4 ≤ B) :
    let S := (w.atSlot p g a u B).setup
    perCopy h (Stage.axis w.readers) S.summed ∘ w.load p g a u n L h B =
      w.output p g a u n L h B := by
  let r := (w.atSlot p g a u B).cuts
  funext x z
  let j := unpack h (Stage.axis w.readers) z
  let data := fun v r y => x (j.1,v,r,y)
  have hs := p.stage w.setup g a u n L data hb r
  change (w.atSlot p g a u B).setup.summed (readCopy h (Stage.axis w.readers) j.1
    (w.load p g a u n L h B x)) j.2 = _
  rw [w.read_load,← Setup.simultaneous _ r]
  exact congrFun ((congrArg (Stage.original r.stages) hs.1).trans hs.2) j.2

abbrev Raw (blocks : List (List Job)) (h t : Nat) := Vec K (Tuple (w.Source blocks h) t)

def placed (B t : Nat) : w.Raw blocks h t → w.Input h t :=
  liftMap (w.load p g a u n L h B) t

def result (B t : Nat) : w.Raw blocks h t → w.Input (h+1) t :=
  liftMap (Stage.padAll h w.readers) t ∘ liftMap (w.output p g a u n L h B) t

theorem mask_placed (hb : 4 ≤ B) (t : Nat) :
    (w.atSlot p g a u B).setup.mask h t ∘ w.placed p g a u n L h B t =
      w.placed p g a u n L h B t := by
  let S := (w.atSlot p g a u B).setup
  rw [Setup.mask_eq]
  exact ((w.load_selects p g a u n L h hb).lifted_comp
    (perCopy_linear h _ S.keep_linear) t).trans
      (congrArg (fun f => liftMap f t) (w.keep_load p g a u n L h hb))

theorem target_placed (hb : 4 ≤ B) (t : Nat) :
    (w.atSlot p g a u B).target h ∘ w.placed p g a u n L h B t =
      w.result p g a u n L h B t := by
  let S := (w.atSlot p g a u B).setup
  have linear : Linear S.summed := by
    rw [← S.simultaneous (w.atSlot p g a u B).cuts,Control.Cuts.correct]
    exact (S.control.product_linear _).comp S.keep_linear
  have e := ((w.load_selects p g a u n L h hb).lifted_comp
    (perCopy_linear h _ linear) t).trans
      (congrArg (fun f => liftMap f t) (w.sum_load p g a u n L h hb))
  exact congrArg (fun f => liftMap (Stage.padAll h w.readers) t ∘ f) e

theorem entrance_wire (hb : 4 ≤ B) (t : Nat) :
    let S := w.atSlot p g a u B
    ∃ gate : Layer.Wire K (Tuple (w.Source blocks h) t) (w.Address h t),
      ∀ {m} (data : Fin m → w.Raw blocks h t) i,
      S.entrance h (w.placed p g a u n L h B t ∘ data) i = gate.eval (data i) := by
  have select := (Selects.padded h (Stage.axis w.readers)).lifted t
  have load := (w.load_selects p g a u n L h hb).lifted t
  obtain ⟨gate,eq⟩ := (select.comp load).wire
  refine ⟨gate,?_⟩
  intro m data i
  refine Eq.trans ?_ (congrFun eq (data i)).symm
  exact congrArg (liftMap (Stage.padAll h w.readers) t)
    (congrFun (w.mask_placed p g a u n L h hb t) (data i))

variable {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A]

theorem read_group (hb : 4 ≤ B) {t m : Nat} (bias : Bias A)
    (c : w.Packets A t) (data : Fin m → w.Raw blocks h t)
    (i : Fin m) (z : w.Address h t) (y : K) :
    let S := w.atSlot p g a u B
    let X := w.placed p g a u n L h B t ∘ data
    S.fromTable bias h X (S.fill bias h c X) i z y =
      w.result p g a u n L h B t (data i) z * y := by
  dsimp only
  refine ((w.atSlot p g a u B).read_value bias h c (w.placed p g a u n L h B t ∘ data) i z y).trans ?_
  exact congrArg (fun x => x z * y) (congrFun (w.target_placed p g a u n L h hb t) (data i))

end
end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
