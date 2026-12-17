import RamFlatRegisters
import StraightScript

/-! Each stage is determined by one list of first keys and three
register listings. The integer coefficient functions and even the
types of register names disappear from the compiler input. -/
namespace ThinMatmul.WordRAM.Flat
open Straight
open GroupedCopies (Target)
open IntegralList (ListForm)
open GroupedRect.Combine (Batch Keys)
open FiniteFormula (grid grid_nd)
open Straight.Tray (project outgoing Tags)
variable {I x y k r e a b c d u v N M : ℕ}

local instance : DecidableEq (Target I x y k).X :=
  inferInstanceAs (DecidableEq (Copy I x y))

structure Frame (I x y k r e u v : ℕ) where
  keys : List (Keys I x y e)
  length : keys.length = r
  first : Listing (Grid u v × Copy I x y) (Grid u v × Keys I x y e)
  right : Listing (Copy I y k) (Fin r)
  decode : Listing (Fin r) (Copy I x k)

def frame (F : ListForm Int (Target I x y k) r e) (B : Batch F u v) :
    Frame I x y k r e u v :=
  ⟨List.ofFn F.choose,List.length_ofFn,freeze B.first,freeze B.right,freeze B.decode⟩

def Frame.choose (L : Frame I x y k r e u v) (i : Fin r) : Keys I x y e :=
  L.keys[i.val]'(L.length.symm ▸ i.isLt)

theorem pick (F : ListForm Int (Target I x y k) r e) (B : Batch F u v) :
    (frame F B).choose = F.choose := by
  funext i
  let pickKey : Fin r → Keys I x y e := F.choose
  change (List.ofFn pickKey)[i.val]'(by simp) = pickKey i
  simp

namespace Frame
variable (L : Frame I x y k r e u v) (P : MM a b c) (T : Tray P.W I d)
  (hx : 0<x) (hk : 0<k)

def left :
    Straight.Add (Grid u v × Grid (a*x) (b*y)) (Grid u v × Tags P.W d x y e) :=
  let before := (project P.x x y).par (grid u v)
  let after := (L.first.lower.par (Schedule.fin d)).route
    (fun i => (i.2.1,T.read i.1 i.2.2.1,i.2.2.2)) id
  (before.tap after).route id (fun w => match w.2 with
    | .inl i => .inl (w.1,i)
    | .inr p => .inr (p.1,w.1,.inr p.2))

def next : Straight.Add (Grid (b*y) (c*k)) (Fin d × Fin r) :=
  (project P.y y k).seq ((L.right.lower.par (Schedule.fin d)).route
    (fun i => (T.read i.1 i.2.1,i.2.2)) id)

def out : Straight.Add (Fin d × Fin r) (Grid (a*x) (c*k)) :=
  outgoing P.z T L.decode.lower hx hk

def plan (hu : 0<u) (hv : 0<v) :
    Batched (a*x) (b*y) (c*k) (Tags P.W d x y e) (Fin d × Fin r) where
  pool := (P.wires.pair (grid x y)).either ((Schedule.fin d).pair (Schedule.fin e))
  no_keys := Dense.distinct_sum _ _ (Dense.distinct_pair _ _ P.nd grid_nd)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _))
  wires := (Schedule.fin d).pair (Schedule.fin r)
  distinct := Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  key p := T.inject p.1 (L.choose p.2)
  first X i := (L.left P T).eval (fun p => X p.2) ((⟨0,hu⟩,⟨0,hv⟩),i)
  right := (L.next P T).eval
  out := (L.out P T hx hk).eval

variable [DecidableEq P.W] (hp : 0 < P.products) (hi : 0<I) (hu : 0<u) (hv : 0<v)
    (rows : N ≤ a*x*u) (inner : M ≤ b*y*v)

set_option exponentiation.threshold 262144
def compile : MM N M (c*k) :=
  let T := arrange P hp hi
  let h := span_spec hu hv
  let C := panelCode h.2.1 h.2.2.1 h.1
  ((L.plan P T hx hk hu hv).build (L.left P T) (L.next P T) (L.out P T hx hk)
    hu h.1 C).cropCode rows inner (Nat.le_refl _)

instance equal : DecidableEq (L.compile P hx hk hp hi hu hv rows inner).W :=
  let h := span_spec hu hv
  inferInstanceAs (DecidableEq (Fin _ × (panelCode h.2.1 h.2.2.1 h.1).W))

set_option maxHeartbeats 700000 in
theorem exact_code (F : ListForm Int (Target I x y k) r e) (B : Batch F u v) :
    (frame F B).compile P hx hk hp hi hu hv rows inner =
      plug P hp F B hi hx hk hu hv rows inner (Nat.le_refl _) := by
  unfold compile plan
  rw [pick]
  simp only [left,next,out,frame,frozen]
  rfl

end Frame
end ThinMatmul.WordRAM.Flat
