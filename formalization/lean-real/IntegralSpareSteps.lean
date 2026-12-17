import IntegralRootSteps
import IntegralSpare
import ThinMatmul.WindowShearParallel

/-!
# Carrying the independent copies through a vector program

This repeats the actual list of lifted rows on each copy. No scalar
or denominator is introduced. Ports are indexed by the cropped
product of the independent copies and the active rank.
-/
namespace ThinMatmul.IntegralAlgebra.Parallel
open IntegralLayers (Factor raw cleared exponent)
open MultiTensor (Rank delta)
open PackedFourier (restoreRank repeated repeated_all apart)
noncomputable section
variable {I J x y k H m P a b : ℕ} {hm : 0 < m} {S : Type}
attribute [local instance] Lean.Grind.Semiring.natCast

def factor (H : ℕ) (f : Factor (extension hm).h (m : E m) S P) :
    Factor (extension hm).h (m : E m) (Fin H × S) P where
  exponent := f.exponent
  rows z := (f.rows z.2).map (Prod.mk z.1)

def repeatSteps (H : ℕ) (fs : StepList hm S P) : StepList hm (Fin H × S) P :=
  fs.map (factor H)

def copies (H : ℕ) (s : Schedule S) := (Schedule.fin H).pair s

theorem distinct (H : ℕ) (s : Schedule S) (nd : s.entries.Nodup) :
    (copies H s).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) nd

theorem cost (H : ℕ) (s : Schedule S) (fs : StepList hm S P) :
    Layer.Sparse.vectorCost (copies H s) P (repeatSteps H fs).length =
      H * Layer.Sparse.vectorCost s P fs.length := by
  simp [Layer.Sparse.vectorCost,copies,repeatSteps,mul_assoc]

theorem power (H : ℕ) (fs : StepList hm S P) : exponent (repeatSteps H fs) = exponent fs := by
  simp [exponent,repeatSteps,Function.comp_def,factor]

theorem edges (H : ℕ) (fs : StepList hm S P) {c : ℕ}
    (bits : ∀ f ∈ cleared fs, EdgeBits m c f) :
    ∀ f ∈ cleared (repeatSteps H fs), EdgeBits m c f := by
  intro f hf z e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hu
  have bit := bits _ (List.mem_map.mpr ⟨g,hg,rfl⟩) z.2
  rcases List.mem_cons.mp he with rfl|he
  · exact bit _ List.mem_cons_self
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact bit _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,hv,rfl⟩))

theorem eval (fs : StepList hm S P) (v : Fin H × S → K hm) (u : Fin H) (i : S) :
    Layer.run (raw (repeatSteps H fs)) v (u,i) =
      Layer.run (raw fs) (fun j => v (u,j)) i := by
  induction fs generalizing v with
  | nil => rfl
  | cons f fs ih =>
    change Layer.run (raw (repeatSteps H fs)) (Layer.applyStep (factor H f).raw v) _ =
      Layer.run (raw fs) (Layer.applyStep f.raw (fun j => v (u,j))) _
    rw [ih]
    apply congrArg (fun x => Layer.run (raw fs) x i)
    funext j
    have h : (factor H f).raw (u,j) = (f.raw j).map (Prod.mk u) := by
      simp only [Factor.raw,IntegralLayers.coeffs,factor,Layer.Row.map,List.map_map,Function.comp_def]
    rw [Layer.applyStep,h,Layer.Row.eval_map]
    rfl

variable (r : Rank (OuterBlocks.simultaneous (K hm) J x y k)) (le : I ≤ H*J)

def slot (dst : Fin r.terms → S) (w : Fin (restoreRank H r le).terms) : Fin H × S :=
  let p := repeated_all r le w
  (p.choose,dst p.choose_spec.choose)

def load (src : GroupedRect.Combine.Block J a b → S → K hm) (i : GroupedRect.Combine.Block I a b) (u : Fin H × S) :=
  if (apart le i).1 = u.1 then src (apart le i).2 u.2 else 0

private theorem at_wire (fs : StepList hm S P) (src : GroupedRect.Combine.Block J a b → S → K hm)
    (dst : Fin r.terms → S) (i : GroupedRect.Combine.Block I a b) (w : Fin (restoreRank H r le).terms) :
    let p := repeated_all r le w
    Layer.run (raw (repeatSteps H fs)) (load le src i) (slot r le dst w) =
      delta (apart le i).1 p.choose *
        Layer.run (raw fs) (src (apart le i).2) (dst p.choose_spec.choose) := by
  intro p
  rw [slot,eval]
  by_cases e : (apart le i).1 = p.choose
  · simp only [load,e,ite_true,delta,Lean.Grind.Semiring.one_mul]
  · simp only [load,e,ite_false,delta,Lean.Grind.Semiring.zero_mul,WindowShear.run_zero]

theorem right (fs : StepList hm S P) (src : GroupedRect.Combine.Block J y k → S → K hm)
    (dst : Fin r.terms → S)
    (h : ∀ i w, Layer.run (raw fs) (src i) (dst w) =
      r.formula.maps.right i (r.wires.get w))
    (i : GroupedRect.Combine.Block I y k) (w : Fin (restoreRank H r le).terms) :
    Layer.run (raw (repeatSteps H fs)) (load le src i) (slot r le dst w) =
      (restoreRank H r le).formula.maps.right i ((restoreRank H r le).wires.get w) := by
  rw [at_wire,h]
  let p := repeated_all r le w
  exact (PackedFourier.restore_right r le i p.choose p.choose_spec.choose).symm.trans
    (congrArg (fun j => (restoreRank H r le).formula.maps.right i
      ((restoreRank H r le).wires.get j)) p.choose_spec.choose_spec.symm)

theorem out (fs : StepList hm S P) (src : GroupedRect.Combine.Block J x k → S → K hm)
    (dst : Fin r.terms → S)
    (h : ∀ i w, Layer.run (raw fs) (src i) (dst w) =
      r.formula.maps.out i (r.wires.get w))
    (i : GroupedRect.Combine.Block I x k) (w : Fin (restoreRank H r le).terms) :
    Layer.run (raw (repeatSteps H fs)) (load le src i) (slot r le dst w) =
      (restoreRank H r le).formula.maps.out i ((restoreRank H r le).wires.get w) := by
  rw [at_wire,h]
  let p := repeated_all r le w
  exact (PackedFourier.restore_out r le i p.choose p.choose_spec.choose).symm.trans
    (congrArg (fun j => (restoreRank H r le).formula.maps.out i
      ((restoreRank H r le).wires.get j)) p.choose_spec.choose_spec.symm)


theorem basis [DecidableEq S] (src : GroupedRect.Combine.Block J a b → S)
    (i : GroupedRect.Combine.Block I a b) :
    load (hm := hm) le (fun u => (extension hm).h.map ∘ Transpose.basis (src u)) i =
      (extension hm).h.map ∘ Transpose.basis ((apart le i).1,src (apart le i).2) := by
  funext u
  by_cases e : (apart le i).1 = u.1
  · simp [load,e,Transpose.basis,Transpose.put,Prod.ext_iff]
  · simp [load,e,Ne.symm e,Transpose.basis,Transpose.put,Prod.ext_iff,(extension hm).h.zero]

end
end ThinMatmul.IntegralAlgebra.Parallel

namespace ThinMatmul.IntegralAlgebra.Prepared
open SmoothOrders PackedFourier BudgetTransfer
open PackedBranch (Shapes config)
open SingleRun (Three)
open SingleRun.Spare (start reserved)
open RunLoans (Tickets CoreResult final)
open IntegralLayers (raw cleared)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ}
variable {n d C m p H : ℕ} {a : Three n d μ}
  {ts us vs : List Ticket} {F G : Shapes (2*d)} {w : needed n a.lists → ℕ}
  (b : Prepared n d μ a (ts ++ us ++ vs) F G)
  (R : Reserved n H (lengthAt n a.lists) p m w)
  (result : CoreResult C a) (tickets : Tickets a ts us vs) (hk : 10504 ≤ C)

def startConfig (C n : ℕ) (F : Shapes (2*d)) := config (start C n d) (RunLoans.initial C d) F
abbrev RootSlot (C n : ℕ) (F : Shapes (2*d)) :=
  RootSteps.Slot (startConfig C n F).Point (2*d) (cap n)

def vectors (C : ℕ) (F : Shapes (2*d)) :=
  Parallel.repeatSteps (reserved n d) (rootVector R (start C n d) (RunLoans.initial C d) F)

def vectorSlots (C n : ℕ) (F : Shapes (2*d)) :=
  Parallel.copies (reserved n d) (RootSteps.slots (startConfig C n F) (cap n))

theorem vectorSlots_nd (C n : ℕ) (F : Shapes (2*d)) :
    (vectorSlots C n F).entries.Nodup :=
  Parallel.distinct _ _ (RootSteps.slots_nd _ _)

def vectorPort (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    Fin (b.spare_rank R result tickets hk reader).terms → Fin (reserved n d) × RootSlot C n F :=
  Parallel.slot (b.active_rank R result tickets reader) (b.restored hk)
    (RootSteps.ports (startConfig C n F) (cap_pos n))

def activeBody (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :=
  b.body R (start C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0) reader

def bodyY (i : Input (activeCopies C a) (final C a 2) (final C a 0))
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :=
  let L := startConfig C n F
  RootSteps.load (C := cap n) (hm := R.1) (RootSteps.ys L) (RootSteps.pickY L)
    ((b.activeBody R result tickets reader).maps.right i)

def bodyZ (i : Input (activeCopies C a) (final C a 1) (final C a 0))
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :=
  let L := startConfig C n F
  RootSteps.load (C := cap n) (hm := R.1) (RootSteps.zs L) (RootSteps.pickZ L)
    ((b.activeBody R result tickets reader).maps.out i)

theorem spare_right (output : ∀ i, (F i).output = .x) (small : ∀ i, (F i).y ≤ cap n)
    (i : Input (actualCopies C a) (final C a 2) (final C a 0))
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _)
    (j : Fin (b.spare_rank R result tickets hk reader).terms) :
    Layer.run (raw (vectors R C F)) (Parallel.load (b.restored hk) (fun z => b.bodyY R result tickets z reader) i)
      (b.vectorPort R result tickets hk reader j) =
        (b.spare_rank R result tickets hk reader).formula.maps.right i
          ((b.spare_rank R result tickets hk reader).wires.get j) :=
  Parallel.right (b.active_rank R result tickets reader) (b.restored hk)
    (rootVector R (start C n d) (RunLoans.initial C d) F)
    (fun z => b.bodyY R result tickets z reader) (RootSteps.ports (startConfig C n F) (cap_pos n))
    (fun i j => b.rootVector_right R _ _ le_rfl (balance result tickets 1) (balance result tickets 2)
      (balance result tickets 0) output small i j reader) i j

theorem spare_out (output : ∀ i, (F i).output = .x) (small : ∀ i, (F i).z ≤ cap n)
    (i : Input (actualCopies C a) (final C a 1) (final C a 0))
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _)
    (j : Fin (b.spare_rank R result tickets hk reader).terms) :
    Layer.run (raw (vectors R C F)) (Parallel.load (b.restored hk) (fun z => b.bodyZ R result tickets z reader) i)
      (b.vectorPort R result tickets hk reader j) =
        (b.spare_rank R result tickets hk reader).formula.maps.out i
          ((b.spare_rank R result tickets hk reader).wires.get j) :=
  Parallel.out (b.active_rank R result tickets reader) (b.restored hk)
    (rootVector R (start C n d) (RunLoans.initial C d) F)
    (fun z => b.bodyZ R result tickets z reader) (RootSteps.ports (startConfig C n F) (cap_pos n))
    (fun i j => b.rootVector_out R _ _ le_rfl (balance result tickets 1) (balance result tickets 2)
      (balance result tickets 0) output small i j reader) i j

theorem spare_vector_cost (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    let r := (b.spare_rank R result tickets hk reader).terms
    let L := vectors R C F
    (vectorSlots C n F).size = r ∧ L.length = 2*d ∧ IntegralLayers.exponent L = 0 ∧
    (∀ f ∈ cleared L, EdgeBits m 0 f) ∧
    2 * Layer.Sparse.vectorCost (vectorSlots C n F) (cap n) L.length ≤ r*2^(3*d) := by
  obtain ⟨sz,depth,pow,edge,cost⟩ := b.rootVector_cost R (start C n d) (RunLoans.initial C d)
    le_rfl (balance result tickets 1) (balance result tickets 2) (balance result tickets 0) reader
  dsimp only
  rw [spare_rank,restore_terms]
  unfold vectorSlots vectors startConfig
  refine ⟨?_,?_,(Parallel.power _ _).trans pow,Parallel.edges _ _ edge,?_⟩
  · rw [Parallel.copies,Schedule.size_pair,Schedule.size_fin]
    exact congrArg (reserved n d * ·) sz
  · rw [Parallel.repeatSteps,List.length_map,depth]
  · rw [Parallel.cost,Nat.mul_left_comm,Nat.mul_assoc _ (active_rank _ _ _ _ reader).terms]
    exact Nat.mul_le_mul_left _ cost

end
end ThinMatmul.IntegralAlgebra.Prepared
