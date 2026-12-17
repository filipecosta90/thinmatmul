import RamWireArchive

/-! A grouped stage can be materialized from four independent bit
streams with static dimensions. The check on key rows states only
that the indicated number of ordinals decode. It follows from
encoding any frame and carries no gate or coefficient data. -/
namespace ThinMatmul.WordRAM.Flat
open Physical Straight
open GroupedRect.Combine (Keys)
open FiniteFormula (grid grid_nd)
open Straight.Tray (project outgoing Tags)

variable {I x y k r e u v a b c d N M : ℕ}

namespace Physical

def readKey (p : Port (Keys I x y e)) (code : Bits) (i : Fin r) :=
  let l := (decodeKeys code).1
  let w := seek (num i.val) l
  ((p.get w.1).map Prod.fst,4*(i.val+1)+w.2+p.read w.1)

structure Image (I x y k r e u v : ℕ) where
  key : Bits
  aCode : Bits
  bCode : Bits
  cCode : Bits
  present : ∀ i : Fin r, (readKey (Port.keys I x y e) key i).1.isSome

structure Sheet (I x y k r e u v : ℕ) where
  choose : Fin r → Keys I x y e
  first : Straight.Add (Grid u v × Copy I x y) (Grid u v × Keys I x y e)
  right : Straight.Add (Copy I y k) (Fin r)
  decode : Straight.Add (Fin r) (Copy I x k)

def load (m : Image I x y k r e u v) : Sheet I x y k r e u v where
  choose i := (readKey (Port.keys I x y e) m.key i).1.get (m.present i)
  first := (assemble m.aCode).1.decode (Frame.firstIn I x y u v) (Frame.firstOut I x y e u v)
  right := (assemble m.bCode).1.decode (Port.block I y k) (Port.fin r)
  decode := (assemble m.cCode).1.decode (Port.fin r) (Port.block I x k)

namespace Sheet
variable (D : Sheet I x y k r e u v) (P : MM a b c) (T : Tray P.W I d)
    (hx : 0<x) (hk : 0<k)

def left :
    Straight.Add (Grid u v × Grid (a*x) (b*y)) (Grid u v × Tags P.W d x y e) :=
  let before := (project P.x x y).par (grid u v)
  let after := (D.first.par (Schedule.fin d)).route
    (fun i => (i.2.1,T.read i.1 i.2.2.1,i.2.2.2)) id
  (before.tap after).route id (fun w => match w.2 with
    | .inl i => .inl (w.1,i)
    | .inr p => .inr (p.1,w.1,.inr p.2))

def next : Straight.Add (Grid (b*y) (c*k)) (Fin d × Fin r) :=
  (project P.y y k).seq ((D.right.par (Schedule.fin d)).route
    (fun i => (T.read i.1 i.2.1,i.2.2)) id)

def out : Straight.Add (Fin d × Fin r) (Grid (a*x) (c*k)) :=
  outgoing P.z T D.decode hx hk

def plan (hu : 0<u) (hv : 0<v) :
    Batched (a*x) (b*y) (c*k) (Tags P.W d x y e) (Fin d × Fin r) where
  pool := (P.wires.pair (grid x y)).either ((Schedule.fin d).pair (Schedule.fin e))
  no_keys := Dense.distinct_sum _ _ (Dense.distinct_pair _ _ P.nd grid_nd)
    (Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _))
  wires := (Schedule.fin d).pair (Schedule.fin r)
  distinct := Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  key p := T.inject p.1 (D.choose p.2)
  first X i := (D.left P T).eval (fun p => X p.2) ((⟨0,hu⟩,⟨0,hv⟩),i)
  right := (D.next P T).eval
  out := (D.out P T hx hk).eval

set_option exponentiation.threshold 262144

def compile [DecidableEq P.W] (hp : 0 < P.products) (hi : 0<I) (hu : 0<u) (hv : 0<v)
    (rows : N ≤ a*x*u) (inner : M ≤ b*y*v) : MM N M (c*k) :=
  let T := arrange P hp hi
  let h := span_spec hu hv
  let C := panelCode h.2.1 h.2.2.1 h.1
  ((D.plan P T hx hk hu hv).build (D.left P T) (D.next P T) (D.out P T hx hk)
    hu h.1 C).cropCode rows inner (Nat.le_refl _)
end Sheet

end Physical

namespace Frame
variable (L : Frame I x y k r e u v)

def image : Physical.Image I x y k r e u v where
  key := keysTape (Port.keys I x y e) L.keys
  aCode := listingBits (firstIn I x y u v) (firstOut I x y e u v) L.first
  bCode := listingBits (Port.block I y k) (Port.fin r) L.right
  cCode := listingBits (Port.fin r) (Port.block I x k) L.decode
  present i := by
    change (L.physicalKey i).1.isSome
    rw [(L.physicalKey_ok i).1]
    rfl

def specified : Sheet I x y k r e u v := ⟨L.choose,L.first.lower,L.right.lower,L.decode.lower⟩

theorem load_ok : Physical.load L.image = L.specified := by
  have choose : (Physical.load L.image).choose = L.choose := by
    funext i
    let p := readKey (Port.keys I x y e) L.image.key i
    have e : p.1 = some (L.choose i) := (L.physicalKey_ok i).1
    exact Option.some.inj ((Option.some_get (L.image.present i)).trans e)
  obtain ⟨first,right,out⟩ := L.physical_eq
  change (Physical.load L.image) =
    ⟨L.choose,L.first.lower,L.right.lower,L.decode.lower⟩
  rw [← choose,←first,←right,←out]
  rfl

set_option exponentiation.threshold 262144
theorem compile_bits (P : MM a b c) [DecidableEq P.W] (hx : 0<x) (hk : 0<k)
    (hp : 0 < P.products) (hi : 0<I) (hu : 0<u) (hv : 0<v)
    (rows : N ≤ a*x*u) (inner : M ≤ b*y*v) :
    (Physical.load L.image).compile P hx hk hp hi hu hv rows inner =
      L.compile P hx hk hp hi hu hv rows inner := by
  rw [L.load_ok]
  rfl

end Frame
end ThinMatmul.WordRAM.Flat
