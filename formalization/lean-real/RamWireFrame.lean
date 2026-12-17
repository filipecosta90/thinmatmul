import RamWireAllowance

/-! Instantiate bit-list ports on the actual grouped frame. The cost
of each listing includes the physical stream, numbered register tape,
and decoded gate operands. Source-side dimension and count headers
are unary and charged separately from the records. -/
namespace ThinMatmul.WordRAM.Flat.Frame
open Physical Straight
open GroupedRect.Combine (Keys)
variable {I x y k r e u v z : ℕ} (L : Frame I x y k r e u v)

def firstIn (I x y u v : ℕ) := (Port.grid u v).pair (Port.block I x y)
def firstOut (I x y e u v : ℕ) := (Port.grid u v).pair (Port.keys I x y e)
def keyWidth := L.keys.length + (Port.keys I x y e).width + (Port.keys I x y e).price
def labels (z : ℕ) := 512*(z+1)

def physicalSetup :=
  64*(L.size+1) +
  prepare (firstIn I x y u v) (firstOut I x y e u v) L.first +
  prepare (Port.block I y k) (Port.fin r) L.right +
  prepare (Port.fin r) (Port.block I x k) L.decode +
  keyTime (Port.keys I x y e) L.keys

def physicalProbe :=
  max (cap (firstIn I x y u v) (firstOut I x y e u v) L.first)
    (max (cap (Port.block I y k) (Port.fin r) L.right)
      (max (cap (Port.fin r) (Port.block I x k) L.decode)
        (256*(L.keyWidth+1)^2)))

theorem frame_rooms (h : L.Bounded z) :
    Physical.Room (firstIn I x y u v) (firstOut I x y e u v) L.first (labels z) ∧
    Physical.Room (Port.block I y k) (Port.fin r) L.right (labels z) ∧
    Physical.Room (Port.fin r) (Port.block I x k) L.decode (labels z) ∧
    L.keyWidth ≤ labels z := by
  have bound := h.1
  unfold size at bound
  have up {A B : Type} (p : Listing A B) (hh : p.Bounded (2*z+1)) :
      p.Bounded (labels z) := by
    have le : 2*z+1 ≤ labels z := by unfold labels;omega
    exact ⟨fun _ k => (hh.1 _ k).trans_le le,fun _ k => (hh.2.1 _ k).trans_le le,
      fun _ k => (hh.2.2 _ k).trans_le le⟩
  refine ⟨⟨?_,up _ h.2.1,?_,?_⟩,⟨?_,up _ h.2.2.1,?_,?_⟩,
    ⟨?_,up _ h.2.2.2,?_,?_⟩,?_⟩
  all_goals simp only [labels,keyWidth,firstIn,firstOut,Port.keys,Port.grid,
    Port.block,Port.fin,Port.pair,Port.plus]
  all_goals omega

theorem physical_bound (z : ℕ) (h : L.Bounded z) :
    L.physicalSetup ≤ 2^46*(z+1)^3 ∧ L.physicalProbe ≤ 2^30*(z+1)^2 := by
  obtain ⟨f,rw',o,key⟩ := L.frame_rooms h
  have a : labels z+1 ≤ 513*(z+1) := by unfold labels;omega
  have b := h.1
  have p := key_bounds (Port.keys I x y e) L.keys (b:=labels z)
    (by unfold keyWidth at key;omega)
    (by unfold keyWidth at key;omega)
    (by unfold keyWidth at key;omega)
  constructor
  · unfold physicalSetup
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ b))
        (prepare_le _ _ _ f)) (prepare_le _ _ _ rw')) (prepare_le _ _ _ o)) p.1).trans
    have big := Nat.pow_le_pow_left a 3
    have one := Nat.le_self_pow (by decide : 3 ≠ 0) (z+1)
    rw [mul_pow] at big
    omega
  · have d : 256*(labels z+1)^2 ≤ 2^30*(z+1)^2 := by
      have big := Nat.pow_le_pow_left a 2
      rw [mul_pow] at big
      omega
    exact (max_le (cap_le _ _ _ f) (max_le (cap_le _ _ _ rw')
      (max_le (cap_le _ _ _ o)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ key) 2))))).trans d

def physicalKey (i : Fin r) :=
  inspectKey (Port.keys I x y e) L.keys ⟨i.val,L.length.symm ▸ i.isLt⟩

theorem physicalKey_ok (i : Fin r) :
    (L.physicalKey i).1 = some (L.choose i) ∧ (L.physicalKey i).2 ≤ L.physicalProbe := by
  have q := key_bounds (Port.keys I x y e) L.keys (b:=L.keyWidth)
    (by unfold keyWidth;omega) (by unfold keyWidth;omega) (by unfold keyWidth;omega)
  exact ⟨key_eq _ _ _, (q.2 _).trans ((le_max_right ..).trans
    ((le_max_right ..).trans (le_max_right ..)))⟩

theorem physical_calls :
    (∀ i, ((parsed (firstIn I x y u v) (firstOut I x y e u v) L.first).query
      (firstIn I x y u v) (firstOut I x y e u v) i).2 ≤ L.physicalProbe) ∧
    (∀ i, ((parsed (Port.block I y k) (Port.fin r) L.right).query
      (Port.block I y k) (Port.fin r) i).2 ≤ L.physicalProbe) ∧
    ∀ i, ((parsed (Port.fin r) (Port.block I x k) L.decode).query
      (Port.fin r) (Port.block I x k) i).2 ≤ L.physicalProbe :=
  ⟨fun i => (probe_le _ _ _ i).trans (le_max_left ..),
    fun i => (probe_le _ _ _ i).trans ((le_max_left ..).trans (le_max_right ..)),
    fun i => (probe_le _ _ _ i).trans ((le_max_left ..).trans
      ((le_max_right ..).trans (le_max_right ..)))⟩

theorem physical_eq :
    materialize (firstIn I x y u v) (firstOut I x y e u v) L.first = L.first.lower ∧
    materialize (Port.block I y k) (Port.fin r) L.right = L.right.lower ∧
    materialize (Port.fin r) (Port.block I x k) L.decode = L.decode.lower :=
  ⟨materialize_eq ..,materialize_eq ..,materialize_eq ..⟩

end ThinMatmul.WordRAM.Flat.Frame
