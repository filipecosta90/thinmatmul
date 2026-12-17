import ThinMatmul.MultiRules
import ThinMatmul.BatchCanonical

/-! A simultaneous record of the surviving polynomial factors and
the three accumulated dots. Each dot joins two legs. Rotation changes
which leg is held in a batch. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.PackedDigit
open ThinMatmul.BatchRestriction ThinMatmul.Panel
universe u
variable {K : Type u} [CommRing K] {s : Nat}

inductive Leg where
  | x | y | z
deriving DecidableEq

structure Shape where
  x : Nat
  y : Nat
  z : Nat
  output : Leg

def Shape.ok (p : Shape) (x y z : Nat) : Prop :=
  match p.output with
  | .x => y + z = x
  | .y => z + x = y
  | .z => x + y = z

instance (p : Shape) (x y z : Nat) : Decidable (p.ok x y z) := by
  unfold Shape.ok
  cases p.output <;> exact inferInstanceAs (Decidable (_ = _))

def Shape.turn (p : Shape) : Shape :=
  ⟨p.y,p.z,p.x,match p.output with | .x => .z | .y => .x | .z => .y⟩

theorem Shape.ok_turn (p : Shape) (x y z : Nat) :
    p.turn.ok y z x ↔ p.ok x y z := by
  cases p with | mk _ _ _ o => cases o <;> rfl

structure Config (s : Nat) where
  copies : Nat
  xy : Nat
  yz : Nat
  zx : Nat
  factors : Fin s → Shape

abbrev Coord (I U V s : Nat) := Fin I × Fin U × Fin V × (Fin s → Nat)

def schedule (I U V : Nat) (a : Fin s → Nat) : List (Coord I U V s) :=
  cross (List.finRange I) (cross (List.finRange U) (cross (List.finRange V) (axes s a)))

theorem scheduled {I U V : Nat} {a : Fin s → Nat} {x : Coord I U V s} :
    x ∈ schedule I U V a ↔ ∀ i, x.2.2.2 i < a i :=
  ⟨fun h => (axes_mem _ _).mp (member (member (member h).2).2).2,
    fun h => mem_pair (List.mem_finRange _) (mem_pair (List.mem_finRange _)
      (mem_pair (List.mem_finRange _) ((axes_mem _ _).mpr h)))⟩

theorem schedule_nd (I U V : Nat) (a : Fin s → Nat) :
    (schedule I U V a).Nodup :=
  cross_nodup (List.nodup_finRange _) (cross_nodup (List.nodup_finRange _)
    (cross_nodup (List.nodup_finRange _) (axes_nodup _)))

namespace Config

abbrev X (G : Config s) := Coord G.copies G.xy G.zx s
abbrev Y (G : Config s) := Coord G.copies G.yz G.xy s
abbrev Z (G : Config s) := Coord G.copies G.zx G.yz s

def good (G : Config s) (x : G.X) (y : G.Y) (z : G.Z) : Prop :=
  (x.1 = y.1 ∧ y.1 = z.1 ∧ y.2.1 = z.2.2.1) ∧
  (x.2.1 = y.2.2.1 ∧ z.2.1 = x.2.2.1) ∧
  ∀ i, (G.factors i).ok (x.2.2.2 i) (y.2.2.2 i) (z.2.2.2 i)

instance (G : Config s) (x : G.X) (y : G.Y) (z : G.Z) : Decidable (G.good x y z) := by
  unfold good
  infer_instance

def tensor (G : Config s) (K : Type u) [CommRing K] : Tensor K where
  X := G.X
  Y := G.Y
  Z := G.Z
  xs := schedule _ _ _ (Shape.x ∘ G.factors)
  ys := schedule _ _ _ (Shape.y ∘ G.factors)
  zs := schedule _ _ _ (Shape.z ∘ G.factors)
  coeff x y z := if G.good x y z then 1 else 0

theorem distinct (G : Config s) : (G.tensor K).Distinct :=
  ⟨schedule_nd .., schedule_nd .., schedule_nd ..⟩

def turn (G : Config s) : Config s :=
  ⟨G.copies,G.yz,G.zx,G.xy,Shape.turn ∘ G.factors⟩

theorem tensor_turn (G : Config s) : G.turn.tensor K = (G.tensor K).cycle := by
  have he : (fun (y : G.turn.X) (z : G.turn.Y) (x : G.turn.Z) => if G.turn.good y z x then (1:K) else 0) =
      fun (y : G.Y) (z : G.Z) (x : G.X) => if G.good x y z then 1 else 0 := by
    funext y z x
    have h : G.turn.good y z x ↔ G.good x y z := by
      simp only [good,turn,Function.comp_apply,Shape.ok_turn]
      grind
    by_cases hh : G.good x y z <;> simp only [h,hh,↓reduceIte]
  unfold tensor Tensor.cycle
  rw [he]
  rfl

theorem turn_three (G : Config s) : G.turn.turn.turn = G := by
  have h : (Shape.turn ∘ Shape.turn ∘ Shape.turn ∘ G.factors) = G.factors := by
    funext i
    simp only [Function.comp_apply]
    cases G.factors i with | mk _ _ _ o => cases o <;> rfl
  exact congrArg (Config.mk G.copies G.xy G.yz G.zx) h
end Config
end ThinMatmul.MultiState
