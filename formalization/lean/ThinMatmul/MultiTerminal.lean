import ThinMatmul.MultiState
import ThinMatmul.Copies

/-!
# The terminal coordinate restriction

Set every polynomial coefficient index to zero on all three legs.
The old dots supply respectively the inner, column and row indices.
Crops on the four independent dimensions may discard excess copies
or nonsquare sides.
-/

namespace ThinMatmul.MultiTerminal
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.MultiState
open ThinMatmul.Copies (XIndex YIndex)
universe u
variable {K : Type u} [CommRing K] {s d b k : Nat}

def entry (x : XIndex d b) (y z : YIndex d b k) : K :=
  delta z.1 x.1 * (delta z.2.1 x.2.1 * delta (z.1,x.2.2,z.2.2) y)

def copies (K : Type u) [CommRing K] (d b k : Nat) : Tensor K where
  X := XIndex d b
  Y := YIndex d b k
  Z := YIndex d b k
  xs := (Copies.schedule d b b).entries
  ys := (Copies.schedule d b k).entries
  zs := (Copies.schedule d b k).entries
  coeff := entry

theorem schedule_nd (d b k : Nat) : (Copies.schedule d b k).entries.Nodup :=
  Dense.distinct_pair _ _ (List.nodup_finRange _) FiniteFormula.grid_nd

theorem entry_eq (x : XIndex d b) (y z : YIndex d b k) :
    entry x y z = if ((x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.2 = z.2.2) ∧
      (x.2.2 = y.2.1 ∧ z.2.1 = x.2.1)) then (1 : K) else 0 := by
  simp only [entry,delta,Prod.ext_iff]
  grind

variable (G : Config s) (hd : d ≤ G.copies) (hx : b ≤ G.xy) (hz : b ≤ G.zx) (hk : k ≤ G.yz)

def X (x : XIndex d b) : G.X :=
  (Fin.castLE hd x.1,Fin.castLE hx x.2.2,Fin.castLE hz x.2.1,fun _ => 0)

def Y (y : YIndex d b k) : G.Y :=
  (Fin.castLE hd y.1,Fin.castLE hk y.2.2,Fin.castLE hx y.2.1,fun _ => 0)

def Z (z : YIndex d b k) : G.Z :=
  (Fin.castLE hd z.1,Fin.castLE hz z.2.1,Fin.castLE hk z.2.2,fun _ => 0)

theorem eq_zero (p : Shape) : p.ok 0 0 0 := by
  unfold Shape.ok
  cases p.output <;> rfl

theorem terminal_coeff (x : XIndex d b) (y z : YIndex d b k) :
    (G.tensor K).coeff (X G hd hx hz x) (Y G hd hx hk y) (Z G hd hz hk z) =
    entry x y z := by
  rw [entry_eq]
  simp [Config.tensor,Config.good,X,Y,Z,eq_zero,Fin.ext_iff]

def crop (G : Config s) (hd : d ≤ G.copies) (hx : b ≤ G.xy)
    (hz : b ≤ G.zx) (hk : k ≤ G.yz)
    (pos : ∀ i, 0 < (G.factors i).x ∧ 0 < (G.factors i).y ∧ 0 < (G.factors i).z) :
    Restriction (G.tensor K) (copies K d b k) := by
  let A := G.tensor K
  let B := copies K d b k
  letI : DecidableEq A.X := (inferInstance : DecidableEq G.X)
  letI : DecidableEq A.Y := (inferInstance : DecidableEq G.Y)
  letI : DecidableEq A.Z := (inferInstance : DecidableEq G.Z)
  refine ⟨route A B (X G hd hx hz) (Y G hd hx hk) (Z G hd hz hk),
    route_valid (A := A) (B := B) G.distinct _ _ _ ?_ ?_ ?_ ?_⟩
  · exact fun x _ => scheduled.mpr (fun i => (pos i).1)
  · exact fun y _ => scheduled.mpr (fun i => (pos i).2.1)
  · exact fun z _ => scheduled.mpr (fun i => (pos i).2.2)
  · exact fun x _ y _ z _ => terminal_coeff G hd hx hz hk x y z

end ThinMatmul.MultiTerminal
