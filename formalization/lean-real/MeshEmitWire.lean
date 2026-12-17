import MeshJoint
import RamPortPrice
import StraightAlgebraPass

/-! Lower a simultaneous list to numbered, explicit gate operands.
The first network has two extra singleton coordinates; the relabeling
is the one used by the simultaneous circuit. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5100
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Emit
open Scale SmoothOrders ShortListScale IntegralPlain BudgetTransfer
open WordRAM.Flat WordRAM.Flat.Registers Cascade.Compile
open GroupedCopies (Target)
open IntegralList (ListForm merge Piece)
open GroupedRect.Combine (blocks blocks_nd Block Batch)
open IntegralAlgebra (tower)
variable {n I x y k r e b z c : ℕ} {B : Budget}
local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (GroupedRect.Combine.Block I x y))

def signed (L : Frame I x y k r e 1 1) : Straight.Sim I x y k :=
  ⟨_,Schedule.fin r,List.nodup_finRange _,
    Straight.Rename.relabel L.first.compile Prod.snd
      (fun w => ((0,0),L.choose w)),
    L.right.compile,L.decode.compile⟩

theorem signed_eq (F : ListForm ℤ (Target I x y k) r e) (N : GroupedRect.Combine.Batch F 1 1) :
    signed (frame F N) = Straight.simultaneousCode F N := by
  rw [signed,WordRAM.Flat.pick F N]
  simp only [frame,Listing.compiled,frozen,Straight.simultaneousCode]

variable (m : choices n → ℕ) (S : ∀ j, Source B I x y k (m j))
    (N : ∀ j, GroupedRect.Combine.Batch (S j).list 1 1)

def schema :
    Three (plain m S N) (registerWidth n I x y k 1 1) :=
  WordRAM.Flat.Registers.emitted (u:=1) (v:=1) (fun j => (S j).piece (weights m S j))
    (fun j => (S j).code (weights m S j) (N j))
    (fun j => projected (tower (m j)).D (N j)) (indices n)

def routed (names : ∀ j, NamedRaw b 1 (N j)) (ht : 2304 ≤ b)
    (raw : ∀ j, streamSize (N j) ≤ b) (hi : I ≤ b) (hx : x ≤ b) (hk : k ≤ b)
    (hm : ∀ j, Fourier.rank (SmoothOrders.orders (m j)) ≤ b)
    (hp : ∀ j, (S j).products ≤ b) : Wiring (plain m S N) (wiringCost n b) :=
  Wiring.emit (u:=1) (v:=1) (fun j => (S j).piece (weights m S j))
    (fun j => (S j).code (weights m S j) (N j))
    (fun j => Wiring.named (tower (m j)).D (N j) (names j) ht
      (raw j) hi hx hk (hm j) (hp j)) (indices n)

theorem compact : VisitBound (plain m S N) :=
  BatchBuilder.emitted (fun j => (S j).piece (weights m S j))
    (fun j => (S j).code (weights m S j) (N j)) (indices n)
    (fun j => BatchBuilder.projected (tower (m j)).D (N j))

def issue (w : Wiring (plain m S N) (wiringCost n b)) :=
  let l := schema m S N
  let fr := w.frameOf l
  (signed fr, w.visits l + fr.visits + (fr.size+1)^2)

theorem issue_exact (w : Wiring (plain m S N) (wiringCost n b)) :
    (issue m S N w).1 = Engine.emit m S N := by
  unfold issue
  dsimp only
  have f : w.frameOf (schema m S N) = frame (merge (pieces m S)) (plain m S N) := by
    simp only [Wiring.frameOf,frame,Wired.number_eq]
  rw [f]
  exact signed_eq _ _

theorem limit (w : Wiring (plain m S N) (wiringCost n b)) (vis : (indices n).length ≤ c)
    (ok : Compiled n B (pieces m S)) (good : ∀ j, (S j).Good (N j))
    (h : ∀ j, 0<m j ∧ m j ≤ dim n) (small : ∀ j, (weights m S j).natAbs ≤ 2^bezoutBits n B)
    (work : (Engine.emit m S N).work ≤ z)
    (big : 1≤z) (hi : I≤z) (hx : x≤z) (hy : y≤z) (hk : k≤z)
    (he : ((pieces m S).map Piece.extra).sum ≤ z) :
    (issue m S N w).2 ≤ postPrice c b (space z + z) + 100*(space z)^2 + (space z+1)^2 := by
  obtain ⟨a,b',c',_⟩ := Source.fuse_spec m S (weights m S) N (indices n) h small good
  have eq := (Straight.simultaneousCode_spec (merge (pieces m S)) ok.exact_list (plain m S N)
    a b' c').2.2
  unfold Engine.emit at work
  rw [eq] at work
  let P := plain m S N
  change P.first.cost + P.right.cost + ((pieces m S).map Piece.products).sum + P.decode.cost ≤ z at work
  have f : (frame (merge (pieces m S)) P).size ≤ space z :=
    footprint (compact m S N) hi hx hy hk (by omega) he big big
      (by omega) (by omega) (by omega)
  obtain ⟨e,p⟩ := postPrice_bound w (schema m S N) (z:=space z+z)
    (by change P.first.cost ≤ _;omega) (by change P.right.cost ≤ _;omega)
    (by change P.decode.cost ≤ _;omega) (f.trans (Nat.le_add_right ..)) vis
  unfold issue
  dsimp only
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add p ((Frame.visits_bound _).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f 2))))
      (Nat.pow_le_pow_left (Nat.succ_le_succ f) 2)

end ThinMatmul.Aspect.Mesh.Emit
