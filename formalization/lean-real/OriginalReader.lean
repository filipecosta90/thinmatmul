import OriginalInputs
import ReaderBlock

/-!
# Original input ports for a dyadic reader block

Each active address has h possible values per copy digit. A spare value
is used only inside the network. A block may change residue partitions
while keeping the same outer address, or use the fixed reader layout
with the entrance mask applied on the original input coordinates.
-/
namespace ThinMatmul.WindowPower.Unpadded
open SpareCopies
universe u
variable {J S : Type} {K : Type u} [Lean.Grind.CommRing K]

theorem padded_lift (a : Layout J S) (t : Nat) (X : List J → K) :
    padded a t X = liftMap (extend a) t (fun z => X (entries t z)) := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    funext z
    simp only [padded, liftMap, kron, entries, ih]

theorem padded_word (a : Layout J S) (t : Nat) (x : Tuple J t → K) :
    padded a t (byWord t x) = liftMap (extend a) t x := by
  rw [padded_lift]
  exact congrArg _ (funext (byWord_read t x))

theorem shrink_iff (h r : Nat) (x : addresses (h+1) r) (i : addresses h r) :
    Carrier.shrink h r x = some i ↔ widen h r i = x := by
  constructor
  · intro hit
    rcases live_or_spare h r x with ⟨j,rfl⟩|sp
    · rw [Carrier.shrink_live, Option.some.injEq] at hit
      rw [hit]
    · rw [Carrier.shrink_spare _ _ _ sp] at hit
      contradiction
  · rintro rfl
    exact Carrier.shrink_live h r i

end ThinMatmul.WindowPower.Unpadded

namespace ThinMatmul.ReaderPolicy.DyadicBlock.Budget
open BlockVariance BlockVariance.Reader SpareCopies Layer WindowPower
open RealScores
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {N d b k φ q t : Nat}
    (w : Budget K N d b k) (h : Nat)

def cellLayout : Unpadded.Layout (WindowShear.Cells h (roots w.readers))
    (WindowShear.Cells (h+1) (roots w.readers)) where
  orig := WindowShear.slots h (roots w.readers)
  slots := w.ports h
  unique := slots_distinct _ _
  distinct := slots_distinct _ _
  place i :=
    let l := Stage.axis w.readers
    let j := unpack h l i
    position (h+1) l (widen h _ j.1) j.2
  atSlot z :=
    let l := Stage.axis w.readers
    let j := unpack (h+1) l z
    (Carrier.shrink h _ j.1).map fun r => position h l r j.2
  exact_slot := by
    intro z i
    let l := Stage.axis w.readers
    change cells (h+1) l at z
    change cells h l at i
    constructor
    · intro he
      obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp he
      dsimp only at *
      rw [unpack_position,(Unpadded.shrink_iff _ _ _ _).mp hr]
      exact position_unpack _ _
    · intro he
      dsimp only at *
      rw [← he,unpack_position,Carrier.shrink_live,Option.map_some]
      exact congrArg some (position_unpack _ _)

theorem cell_extend :
    Unpadded.extend (K := K) (w.cellLayout h) = Stage.padAll h w.readers := by
  funext x
  apply by_copies (l := Stage.axis w.readers)
  intro j
  rcases live_or_spare h _ j with ⟨i,rfl⟩|sp
  · rw [Stage.padAll,padding_copy]
    funext z
    simp only [readCopy,Function.comp_apply,Unpadded.extend,cellLayout,unpack_position,
      Carrier.shrink_live,Option.map_some]
  · rw [Stage.padAll,spare_zero _ _ sp]
    funext z
    simp only [readCopy,Function.comp_apply,Unpadded.extend,cellLayout,unpack_position,
      Carrier.shrink_spare _ _ _ sp,Option.map_none]

def carrierLayout : Unpadded.Layout (Carrier h w.readers.length (Space w.readers))
    (Carrier (h+1) w.readers.length (Space w.readers)) where
  orig := carrier h w.readers
  slots := carrier (h+1) w.readers
  unique := carrier_nd _ _
  distinct := carrier_nd _ _
  place i := (widen h _ i.1,i.2)
  atSlot z := (Carrier.shrink h _ z.1).map fun j => (j,z.2)
  exact_slot := by
    rintro ⟨j,z⟩ ⟨i,x⟩
    rw [Option.map_eq_some_iff]
    simp only [Prod.mk.injEq,Unpadded.shrink_iff]
    constructor
    · rintro ⟨r,hr,rfl,rfl⟩; exact ⟨hr,rfl⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨i,rfl,rfl,rfl⟩

theorem carrier_extend :
    Unpadded.extend (K := K) (w.carrierLayout h) = Carrier.pad h w.readers.length := by
  funext x z
  simp only [Unpadded.extend,carrierLayout,Carrier.pad]
  cases Carrier.shrink h w.readers.length z.1 <;> rfl

private theorem mass (params : WideList.Parameters N φ q t d) (many : 1 < t) :
    2*((2:Nat):ℝ) ≤ Real.exp (gap ℝ N (2*d)) := by
  have hn := params.positive.1
  have hl := params.shapes.2.2.2.2.2 many
  have low : 3*(N*N) ≤ 2*d := by
    have gt : 3 ≤ N^3 := Nat.le_trans (by decide : 3 ≤ 2^3) (Nat.pow_le_pow_left params.pos _)
    exact (Nat.mul_le_mul_right (N*N) gt).trans (by rw [← Nat.pow_two,← Nat.pow_add]; exact hl)
  have bound : (3:ℝ) ≤ gap ℝ N (2*d) := by
    change _ ≤ ((2*d:Nat):ℝ) / ((N:ℝ)*N)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast low
  have := Real.add_one_le_exp (gap ℝ N (2*d))
  norm_num
  linarith

theorem pad_bound (hd : d ≤ N^5) (hh : N^12 ≤ h) :
    (w.ports h).size ≤ (WindowShear.slots h (roots w.readers)).size * 2 := by
  have pp := w.padding hd hh
  have hl : 2 ≤ N^6 := w.hn.trans (Nat.le_self_pow (by decide) N)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < N^6 by omega)
  refine pp.trans ?_
  rw [← Nat.mul_assoc,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (by omega)

private theorem exponent (params : WideList.Parameters N φ q t d) :
    Real.exp (-((t:ℝ)*gap ℝ N (2*d))) ≤ Real.exp (-(2*(q:ℝ)/(N:ℝ)^2)) := by
  have hd : (q:ℝ) ≤ (d:ℝ)*t := by exact_mod_cast params.shapes.2.2.1
  apply Real.exp_le_exp.mpr
  change -((t:ℝ)*(((2*d:Nat):ℝ)/((N:ℝ)*N))) ≤ _
  rw [neg_le_neg_iff,Nat.cast_mul,Nat.cast_ofNat,← mul_div_assoc,pow_two]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

set_option exponentiation.threshold 300 in
theorem original_budget {J S : Type} [DecidableEq J] [DecidableEq S]
    (params : WideList.Parameters N φ q t d) (hk : k ≤ N)
    (a : Unpadded.Layout J S) (fs : List (Step K S (N^5*N^192))) (bs : List (Band S ℝ))
    (pad : a.slots.size ≤ a.orig.size*2)
    (depth : fs.length = (12*d+2)*(parts k w.bands).length+d*slots b w.bands)
    (tests : visits bs = (24*d+12)*(parts k w.bands).length+d*slots b w.bands+1)
    (cap : Bounded bs N (gap ℝ N (2*d))
      ((Stage.scoreFactor w.readers:ℝ)*gap ℝ N (2*d)))
    (mom : Moments bs a.slots (gap ℝ N (2*d)) N exponential) :
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      Unpadded.cost a fs bs N c B ≤ 2*(B*a.orig.size^t*N^265) ∧
      ∀ X : Fin B → List J → K,
        let data := Unpadded.fill a fs bs N c X
        (data.length:ℝ) ≤ (N:ℝ)^17 * (a.orig.size:ℝ)^t * Real.exp (-(2*(q:ℝ)/(N:ℝ)^2)) ∧
        data = Table.fill fs bs a.slots a.distinct N c (fun i => Unpadded.padded a t (X i)) := by
  have hn := params.positive.1
  have hd := params.shapes.2.1
  have pos := Window.Split.gap_pos (A := ℝ) hn w.twice_pos
  obtain ⟨c⟩ := WeightedScan.construct (K:=K) pos (Stage.cap_large w.readers hn w.twice_pos) params.positive.2.1
  have hc := Unpadded.original_inputs a fs bs N pos
    (Stage.cap_large w.readers hn w.twice_pos) params.positive.2.1
    (by decide : 1 ≤ 2) pad (mass params) cap mom c
  refine ⟨c,fun B many => ?_⟩
  obtain ⟨cost,eval⟩ := hc B many
  constructor
  · have charge := cancel_gap pos cost
    have factor : Stage.scoreFactor w.readers = N*(d*slots b w.bands+2*d)+1 := by
      rw [Stage.scoreFactor,w.actions,w.size]
    apply charge.trans
    rw [tests,depth,factor]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 2 (w.charge_bound hd hk _ _ _))
    have sparse (P j : Nat) : Unpadded.overhead P j 2 ≤ 2*Sparse.work P j := by
      rw [Unpadded.overhead,Sparse.work]
      omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (sparse _ _))))
    unfold Table.allowance
    exact le_of_eq (by ac_rfl)
  · intro X
    obtain ⟨size,same⟩ := eval X
    refine ⟨size.trans ?_,same⟩
    have count : (visits bs:ℝ) ≤ (N:ℝ)^15 := by
      rw [tests]
      exact_mod_cast w.tests_bound hd hk
    have square : (2:ℝ)*2 ≤ (N:ℝ)^2 := by
      exact_mod_cast Nat.pow_le_pow_left params.pos 2
    apply mul_le_mul _ (exponent params) (Real.exp_pos _).le (by positivity)
    rw [show 17 = 15+2 by decide,pow_add]
    norm_num
    calc
      _ = (visits bs:ℝ)*(2*2)*(a.orig.size:ℝ)^t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul count square (by positivity)
        (by positivity)) (by positivity)


local instance (h : Nat) (l : List (Reader K N)) :
    DecidableEq (WindowShear.Cells h (roots l)) := cellEq h l

def originalWords {B : Nat} (X : Fin B → w.Input h t) (i : Fin B) :=
  byWord t (w.setup.mask h t (X i))

theorem original_entrance {B : Nat} (X : Fin B → w.Input h t) :
    (fun i => Unpadded.padded (w.cellLayout h) t (w.originalWords h X i)) = w.entrance h X := by
  funext i
  rw [originalWords,Unpadded.padded_word,cell_extend]
  rfl

set_option exponentiation.threshold 300 in
/-- Mask on the original letters, then scan with zero spare registers.
The powered alphabet has h values per copy digit. -/
theorem original_reader (params : WideList.Parameters N φ q t d) (hk : k ≤ N) (hh : N^12 ≤ h) :
    let a := w.cellLayout h
    let fs := w.setup.steps w.cuts (fieldBias (A := ℝ)) h w.hn
    let bs := w.setup.intervals w.cuts (fieldBias (A := ℝ)) h w.hn w.hk
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      Unpadded.cost a fs bs N c B ≤ 2*(B*a.orig.size^t*N^265) ∧
      ∀ X : Fin B → w.Input h t,
        let data := Unpadded.fill a fs bs N c (w.originalWords h X)
        (data.length:ℝ) ≤ (N:ℝ)^17 * (a.orig.size:ℝ)^t * Real.exp (-(2*(q:ℝ)/(N:ℝ)^2)) ∧
        data = w.fill fieldBias h c X ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          w.fromTable (fieldBias (A := ℝ)) h X data i z y = w.target h (X i) z * y := by
  let bias := fieldBias (A := ℝ)
  obtain ⟨c,hc⟩ := w.original_budget params hk (w.cellLayout h)
    (w.setup.steps w.cuts bias h w.hn) (w.setup.intervals w.cuts bias h w.hn w.hk)
    (w.pad_bound h params.shapes.2.1 hh) (w.depth bias h) (w.boundaries bias h)
    (Stage.score_cap bias h w.hn w.cuts.stages w.hk w.twice_pos)
    (w.moments bias h exponential localBounds)
  refine ⟨c,fun B many => ?_⟩
  obtain ⟨cost,eval⟩ := hc B many
  refine ⟨cost,fun X => ?_⟩
  obtain ⟨storage,e⟩ := eval (w.originalWords h X)
  rw [w.original_entrance h X] at e
  refine ⟨storage,e,?_⟩
  rw [e]
  exact w.read_value bias h c X

local instance (h : Nat) (l : List (Reader K N)) :
    DecidableEq (Carrier h l.length (Space l)) := carrierEq h l

theorem original_inject {B : Nat} (X : Fin B → Block.Index w h t → K) :
    (fun i => Unpadded.padded (w.carrierLayout h) t (byWord t (X i))) =
      Block.inject w h t ∘ X := by
  funext i
  rw [Unpadded.padded_word,carrier_extend]
  rfl

set_option exponentiation.threshold 300 in
/-- A single injection suffices even when consecutive windows use
different partitions. Here X is the array at entry to the block.
No per-window mask is inserted into the powered scan. -/
theorem original_windows (D : w.Block ℝ)
    (params : WideList.Parameters N φ q t d) (hk : k ≤ N) (hh : N^12 ≤ h) :
    let a := w.carrierLayout h
    let fs := (D.tape h).steps
    let bs := D.tests h
    ∃ c : w.Packets ℝ t, ∀ B ≥ t,
      Unpadded.cost a fs bs N c B ≤ 2*(B*a.orig.size^t*N^265) ∧
      ∀ X : Fin B → Block.Index w h t → K,
        let data := Unpadded.fill a fs bs N c (fun i => byWord t (X i))
        (data.length:ℝ) ≤ (N:ℝ)^17 * (a.orig.size:ℝ)^t * Real.exp (-(2*(q:ℝ)/(N:ℝ)^2)) ∧
        data = D.fill h c X ∧
        ∀ (i : Fin B) (z : Block.Index w (h+1) t) (y : K),
          D.read h X data i z y = D.target h t (X i) z * y := by
  have pad : (w.carrierLayout h).slots.size ≤ (w.carrierLayout h).orig.size * 2 := by
    change (carrier (h+1) w.readers).size ≤ (carrier h w.readers).size * 2
    rw [carrier_size,carrier_size]
    exact w.pad_bound h params.shapes.2.1 hh
  obtain ⟨moment,cap⟩ := D.estimates h exponential localBounds
  obtain ⟨c,hc⟩ := w.original_budget params hk (w.carrierLayout h)
    (D.tape h).steps (D.tests h) pad (D.length h) (D.visits h) cap moment
  refine ⟨c,fun B many => ?_⟩
  obtain ⟨cost,eval⟩ := hc B many
  refine ⟨cost,fun X => ?_⟩
  obtain ⟨storage,e⟩ := eval (fun i => byWord t (X i))
  rw [w.original_inject h X] at e
  refine ⟨storage,e,?_⟩
  rw [e]
  exact D.exact h c X

open PackedRestriction (Tag Slot Dimensions)
open PackedBranch (Group Job Dots Shapes batches)

set_option exponentiation.threshold 300 in
/-- On a packed input the class mask fixes every placed word.
The unpadded scan can therefore read the placement directly. -/
theorem original_packed {s H radix : Nat} {V : Dots}
    {blocks : List (List Job)} {F G : Shapes s} {bs : List PackedHistory.Batch}
    (p : Padding (batches blocks) bs) (g : Group s H blocks V F G)
    (leg : Fin 3) (u : Tag (batches blocks) × Slot) (n : Nat) (L : Dimensions)
    (hb : 4 ≤ radix) (params : WideList.Parameters N φ q t d) (hk : k ≤ N) (hh : N^12 ≤ h) :
    let S := w.atSlot p g leg u radix
    let a := S.cellLayout h
    let fs := S.setup.steps S.cuts (fieldBias (A := ℝ)) h S.hn
    let tests := S.setup.intervals S.cuts (fieldBias (A := ℝ)) h S.hn S.hk
    ∃ c : S.Packets ℝ t, ∀ B ≥ t,
      Unpadded.cost a fs tests N c B ≤ 2*(B*a.orig.size^t*N^265) ∧
      ∀ data : Fin B → w.Raw blocks h t,
        let X := w.placed p g leg u n L h radix t ∘ data
        let table := Unpadded.fill a fs tests N c (fun i => byWord t (X i))
        (table.length:ℝ) ≤ (N:ℝ)^17 * (a.orig.size:ℝ)^t * Real.exp (-(2*(q:ℝ)/(N:ℝ)^2)) ∧
        ∀ (i : Fin B) (z : w.Address h t) (y : K),
          S.fromTable (fieldBias (A := ℝ)) h X table i z y =
            w.result p g leg u n L h radix t (data i) z * y := by
  let S := w.atSlot p g leg u radix
  obtain ⟨c,hc⟩ := S.original_reader h params hk hh
  refine ⟨c,fun B many => ?_⟩
  obtain ⟨cost,eval⟩ := hc B many
  refine ⟨cost,fun data => ?_⟩
  let X := w.placed p g leg u n L h radix t ∘ data
  have mask : S.originalWords h X = fun i => byWord t (X i) := by
    funext i
    exact congrArg (byWord t) (congrFun (w.mask_placed p g leg u n L h hb t) (data i))
  obtain ⟨storage,e,_⟩ := eval X
  rw [mask] at storage e
  refine ⟨storage,?_⟩
  intro i z y
  exact (congrArg (fun v => S.fromTable (fieldBias (A := ℝ)) h X v i z y) e).trans
    (w.read_group p g leg u n L h hb fieldBias c data i z y)

end ThinMatmul.ReaderPolicy.DyadicBlock.Budget
