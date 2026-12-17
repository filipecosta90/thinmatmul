import ThinMatmul.PackedBranch

/-!
# Reserving a fixed grid before choosing the transforms

Embed each used column as an initial segment of its reserved column.
The resulting inclusion of product grids is independent of all
evaluation points. Pulling the three legs of a diagonal through this
inclusion discards every wire outside the smaller grid.
-/
namespace ThinMatmul.PackedReserve
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedRestriction
universe u
variable {K : Type u} [CommRing K] {d : Nat} {P C : Nat → Nat} {H R : Dimensions}

def Within (d : Nat) (P C : Dimensions) := ∀ a i, i < d → P a i ≤ C a i

def extend : (d : Nat) → (∀ i, i < d → P i ≤ C i) → Eval P d → Eval C d
  | 0,_,_ => ()
  | d+1,h,x =>
    (extend d (fun i hi => h i (Nat.lt_succ_of_lt hi)) x.1,Fin.castLE (h d (Nat.lt_succ_self _)) x.2)

theorem extend_inj (h : ∀ i, i < d → P i ≤ C i) : Function.Injective (extend d h) := by
  induction d with
  | zero => intro x y _; exact Subsingleton.elim (α:=Unit) x y
  | succ d ih =>
    intro x y e
    simp only [extend,Prod.mk.injEq] at e
    have vv := congrArg Fin.val e.2
    exact Prod.ext (ih _ e.1) (Fin.ext vv)

theorem points_all (C : Nat → Nat) (d : Nat) (x : Eval C d) : x ∈ points C d := by
  induction d with
  | zero => cases x; exact List.mem_singleton.mpr rfl
  | succ d ih => exact mem_pair (ih x.1) (List.mem_finRange _)

def embed (h : Within d H R) (x : Wire H d) : Wire R d :=
  (extend d (h 0) x.1,extend d (h 1) x.2.1,extend d (h 2) x.2.2)

theorem embed_inj (h : Within d H R) : Function.Injective (embed h) := by
  intro x y e
  simp only [embed,Prod.mk.injEq] at e
  exact Prod.ext (extend_inj _ e.1) (Prod.ext (extend_inj _ e.2.1) (extend_inj _ e.2.2))

theorem wires_all (R : Dimensions) (d : Nat) (x : Wire R d) : x ∈ wires R d :=
  mem_pair (points_all ..) (mem_pair (points_all ..) (points_all ..))

theorem embed_delta (h : Within d H R) (x y : Wire H d) :
    (delta (embed h x) (embed h y) : K) = delta x y := by
  have iff : embed h x = embed h y ↔ x = y := ⟨fun e => embed_inj h e,congrArg _⟩
  simp only [delta,iff]

def discard (K : Type u) [CommRing K] (h : Within d H R) :
    Restriction (diag K (wires R d)) (diag K (wires H d)) :=
  ⟨_,route_valid (A:=diag K (wires R d)) (B:=diag K (wires H d))
    ⟨wires_nd ..,wires_nd ..,wires_nd ..⟩ (embed h) (embed h) (embed h)
    (fun _ _ => wires_all ..) (fun _ _ => wires_all ..) (fun _ _ => wires_all ..)
    (by intro x _ y _ z _; simp only [embed_delta])⟩

theorem discarded {T : Tensor K} (h : Within d H R)
    (f : Restriction (diag K (wires H d)) T) (z : Wire R d)
    (outside : ∀ x, embed h x ≠ z) :
    let g := (discard K h).thenDo f
    (∀ x, g.maps.left x z = 0) ∧ (∀ y, g.maps.right y z = 0) ∧
      (∀ t, g.maps.out t z = 0) := by
  constructor
  · intro x
    apply PackedRestriction.vanish
    intro i _
    exact (congrArg (_ * ·) (ite_eq_right (outside i))).trans (Semiring.mul_zero _)
  constructor
  · intro x
    apply PackedRestriction.vanish
    intro i _
    exact (congrArg (_ * ·) (ite_eq_right (outside i))).trans (Semiring.mul_zero _)
  · intro x
    apply PackedRestriction.vanish
    intro i _
    exact (congrArg (_ * ·) (ite_eq_right (outside i))).trans (Semiring.mul_zero _)

end ThinMatmul.PackedReserve
