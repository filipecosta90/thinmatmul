import RootLinear
import RootArray

/-!
# Running the initial X program on the actual restored rank

The outer coordinate uses the active copy and the two incident dots.
The independent reserved copy sits inside each root program. Reading
a slot therefore takes exactly one entry of the packed body, or zero.
-/
namespace ThinMatmul.IntegralAlgebra.Initial
open SmoothOrders (needed lengthAt Reserved reservation)
open MultiState (Config Shape)
open Population (ell r)
open SingleRun.Spare (start reserved)
open IntegralLayers (raw)
open Prepared (cap cap_pos)
open RootSteps (bound view load select_load)
open Panel (total total_congr)
open MultiTensor (delta)
noncomputable section
variable {m n d p H C : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

abbrev Star (G : Config (2*d)) := Fin G.copies × Fin G.xy × Fin G.zx
variable (G : Config (2*d)) (e : Star G ≃ Fin (stars C n d))

def star (w : G.Wire) : Star G := (w.1.1,w.1.2.1,w.1.2.2.2)
def pickX (t : Star G) (x : Fin (2*d) → ℕ) : G.X := (t.1,t.2.1,t.2.2,x)
abbrev xs := MultiState.schedule G.copies G.xy G.zx (Shape.x ∘ G.factors)

def readX (u : Fin (reserved n d)) (v : G.X → K R.1) (a : MatrixSlot C n d) : K R.1 :=
  match (visible n d).get a.2 with
  | none => 0
  | some z => if u = z.1 then load (hm := R.1) (xs G) (pickX G) v (e.symm a.1,z.2) else 0

def readPort (j : Fin (reserved n d)) (w : G.Wire) : MatrixSlot C n d :=
  (e (star G w),(visible n d).put (j,bound (cap_pos n) w.2))

def matchStar (s : Star G) (x : G.X) : Prop :=
  x.1 = s.1 ∧ x.2.1 = s.2.1 ∧ x.2.2.1 = s.2.2

instance (s : Star G) (x : G.X) : Decidable (matchStar G s x) := by
  unfold matchStar
  infer_instance

def value (s : Star G) (v : G.X → K R.1) (x : G.X) :=
  if matchStar G s x then v x else 0

theorem fits (small : ∀ i, (G.factors i).x ≤ cap n) (x : G.X) (hx : x ∈ xs G) :
    ∀ i, x.2.2.2 i < cap n := fun i => (MultiState.scheduled.mp hx i).trans_le (small i)

theorem loadedX (small : ∀ i, (G.factors i).x ≤ cap n)
    (u : Fin (reserved n d)) (v : G.X → K R.1) (w : G.Wire)
    (a : Address n d (2*d)) :
    readX R G e u v (e (star G w),(visible n d).put a) =
      total (xs G) (fun t => RootSlices.point u (bound (cap_pos n) t.2.2.2)
        (value R G (star G w) v t) a) := by
  simp only [readX,(visible n d).read,Equiv.symm_apply_apply]
  by_cases h : u = a.1
  · rw [ite_eq_left h]
    rw [select_load _ (MultiState.schedule_nd ..) _ (matchStar G)
      (fun t => t.2.2.2) (cap_pos n)
      (by simp [matchStar,pickX,Prod.ext_iff,eq_comm,and_assoc])
      (fits G small)]
    apply total_congr
    intro t _
    unfold RootSlices.point value
    rw [h]
    simp only [true_and]
    split <;> simp [Lean.Grind.Semiring.mul_one, Lean.Grind.Semiring.mul_zero]
  · simp only [RootSlices.point,h,ite_false,false_and,Panel.total_zero]

private theorem move {U V : Type} {L : Type} [Lean.Grind.CommRing L]
    (xs : List U) (ys : List V) (a : V → L) (b : V → U → L) (c : U → L) :
    total xs (fun x => total ys (fun y => a y * b y x) * c x) =
      total ys (fun y => a y * total xs (fun x => b y x * c x)) := by
  simp only [← BatchRestriction.pull]
  rw [Panel.exchange]
  apply total_congr
  intro x _
  rw [Panel.through_total _ _ (fun u => u*c x) (fun p q => Lean.Grind.Semiring.right_distrib p q _)]
  apply total_congr
  intro y _
  exact Lean.Grind.Semiring.mul_assoc _ _ _


variable (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
  (side : ∀ i, (G.factors i).output = .x) (small : ∀ i, (G.factors i).x ≤ cap n)

include hd side small in
theorem entries (u j : Fin (reserved n d)) (v : G.X → K R.1)
    (w : G.Wire) (hw : w ∈ G.wires (fun _ => cap n)) :
    Layer.run (raw (rootCopies R C hn hu).fs) (readX R G e u v) (readPort G e j w) =
      delta u j * total (xs G) (fun x =>
        v x * PackedFourier.left G (fun _ => rootTransform R) x w) := by
  refine Eq.trans (Parallel.eval (initialProgram R hn hu).fs (readX R G e u v)
    (e (star G w)) ((visible n d).put (j,bound (cap_pos n) w.2))) ?_
  refine (initial_total R hn hd hu G side (xs G) (fun _ => u)
    (fun x => bound (cap_pos n) x.2.2.2) (value R G (star G w) v)
    j (bound (cap_pos n) w.2) _ (loadedX R G e small u v w)).trans ?_
  rw [Panel.through_total _ _ (delta u j * ·) (Lean.Grind.Semiring.left_distrib _)]
  apply total_congr
  intro x hx
  have wp : Fin.val ∘ bound (cap_pos n) w.2 = w.2 :=
    RootSteps.view_bound _ _ ((BatchRestriction.axes_mem _ _).mp (MultiTensor.member hw).2)
  have xp : Fin.val ∘ bound (cap_pos n) x.2.2.2 = x.2.2.2 :=
    RootSteps.view_bound _ _ (fits G small x hx)
  rw [wp,xp]
  simp only [value,matchStar,star,PackedFourier.left]
  by_cases hs : x.1 = w.1.1 ∧ x.2.1 = w.1.2.1 ∧ x.2.2.1 = w.1.2.2.2
  · simp only [hs,true_and,ite_true]
    rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (v x),
      Lean.Grind.Semiring.mul_assoc]
  · simp only [hs,ite_false,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]

open MultiTensor (Restriction Tensor)
variable {B D : Tensor (K R.1)}
    (large : ∀ i, (G.factors i).need ≤ (rootTransform R).n)
    (f : Restriction (G.tensor (K R.1)) B) (g : Restriction B D)

include hd side small in
theorem source_left (u j : Fin (reserved n d)) (x : D.X)
    (w : Fin (RootSteps.source G (rootTransform R) large f g).terms) :
    let L := RootSteps.source G (rootTransform R) large f g
    Layer.run (raw (rootCopies R C hn hu).fs)
      (readX R G e u ((f.thenDo g).maps.left x)) (readPort G e j (L.wires.get w)) =
        delta u j * L.formula.maps.left x (L.wires.get w) := by
  let t := (G.wires (fun _ => cap n)).get w
  refine (entries R G e hn hd hu side small u j _ t (List.get_mem _ _)).trans ?_
  exact congrArg (delta u j * ·) (move (xs G) B.xs (g.maps.left x) f.maps.left
    (fun z => PackedFourier.left G (fun _ => rootTransform R) z t))


open PackedFourier (restoreRank apart repeated_all repeated_get restore_left)

include hd side small in
theorem source_spare {I J x y k : ℕ}
    (g : Restriction B (OuterBlocks.simultaneous (K R.1) J x y k))
    (le : I ≤ reserved n d * J) (i : GroupedRect.Combine.Block I x y)
    (j : Fin (PackedDigit.cross (List.finRange (reserved n d))
      (G.wires (fun _ => cap n))).length) :
    let r := RootSteps.source G (rootTransform R) large f g
    let s := restoreRank (reserved n d) r le
    let z := s.wires.get j
    Layer.run (raw (rootCopies R C hn hu).fs)
      (readX R G e (apart le i).1 ((f.thenDo g).maps.left (apart le i).2))
      (readPort G e z.1 z.2) = s.formula.maps.left i z := by
  let r := RootSteps.source G (rootTransform R) large f g
  obtain ⟨u,w,rfl⟩ := repeated_all r le j
  refine Eq.trans ?_ (restore_left r le i u w).symm
  rw [repeated_get r le u w]
  exact source_left R G e hn hd hu side small large f g
    (apart le i).1 u (apart le i).2 w

end
end ThinMatmul.IntegralAlgebra.Initial

namespace ThinMatmul.IntegralAlgebra.Prepared
open SmoothOrders PackedFourier BudgetTransfer Initial
open PackedBranch (Shapes config Group)
open SingleRun (Three)
open SingleRun.Spare (start reserved)
open RunLoans (Tickets CoreResult final)
open IntegralLayers (raw)
open StoppedList (Input)
noncomputable section
variable {μ : ℕ}
variable {n d C m p H : ℕ} {a : Three n d μ}
  {ts us vs : List Ticket} {F G : Shapes (2*d)} {w : needed n a.lists → ℕ}
  (b : Prepared n d μ a (ts ++ us ++ vs) F G)
  (R : Reserved n H (lengthAt n a.lists) p m w)
  (result : CoreResult C a) (tickets : Tickets a ts us vs) (hk : 10504 ≤ C)

def starIndex (C n : ℕ) (F : Shapes (2*d)) : Initial.Star (startConfig C n F) ≃ Fin (stars C n d) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by
      change start C n d * (2^(C*d)*2^(C*d)) = start C n d * 2^(2*C*d)
      rw [show 2*C*d = C*d+C*d by ring,pow_add])))

def matrixWires (C n : ℕ) (F : Shapes (2*d)) :=
  PackedDigit.cross (List.finRange (reserved n d)) ((startConfig C n F).wires (fun _ => cap n))

def matrixPort (C n : ℕ) (F : Shapes (2*d)) (j : Fin (matrixWires C n F).length) :
    MatrixSlot C n d :=
  let z := (matrixWires C n F).get j
  readPort (startConfig C n F) (starIndex C n F) z.1 z.2

def bodyX (i : Input (actualCopies C a) (final C a 1) (final C a 2))
    (reader : Group.Reader (K R.1) := Group.direct _) :=
  let z := apart (b.restored hk) i
  readX R (startConfig C n F) (starIndex C n F) z.1
    ((b.activeBody R result tickets reader).maps.left z.2)

theorem spare_left (output : ∀ i, (F i).output = .x) (small : ∀ i, (F i).x ≤ cap n)
    (i : Input (actualCopies C a) (final C a 1) (final C a 2))
    (reader : Group.Reader (K R.1)) (j : Fin (matrixWires C n F).length) :
    Layer.run (raw (rootCopies R C b.hn b.hu).fs) (b.bodyX R result tickets hk i reader)
      (matrixPort C n F j) =
        (b.spare_rank R result tickets hk reader).formula.maps.left i
          ((b.spare_rank R result tickets hk reader).wires.get j) := by
  let f := b.play R (start C n d) (RunLoans.initial C d) reader
  let g := b.crop R (start C n d) (RunLoans.initial C d) le_rfl
    (balance result tickets 1) (balance result tickets 2) (balance result tickets 0)
  let G₀ := startConfig C n F
  have big (i : Fin (2*d)) : (F i).need ≤ (rootTransform R).n :=
    (b.large i).trans (cap_order R (.inl (by simp [needed]))).1
  exact source_spare R G₀ (starIndex C n F) b.hn b.hd b.hu output small
    big f g (b.restored hk) i j

end
end ThinMatmul.IntegralAlgebra.Prepared
