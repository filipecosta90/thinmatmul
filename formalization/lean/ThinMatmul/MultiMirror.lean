import ThinMatmul.MultiState

/-! Reflection runs a batch in the opposite order of its two readers.
All three dot coordinates are explicitly rewired. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor
universe u
variable {K : Type u} [CommRing K] {s : Nat}

def Shape.reflect (p : Shape) : Shape :=
  ⟨p.x,p.z,p.y,match p.output with | .x => .x | .y => .z | .z => .y⟩

theorem Shape.ok_reflect (p : Shape) (x y z : Nat) :
    p.reflect.ok x z y ↔ p.ok x y z := by
  cases p with
  | mk _ _ _ o => cases o <;> simp [reflect,ok,Nat.add_comm]

def exchange {I U V : Nat} (x : Coord I U V s) : Coord I V U s :=
  (x.1,x.2.2.1,x.2.1,x.2.2.2)

theorem exchange_mem {I U V : Nat} {f : Fin s → Nat} {x : Coord I U V s}
    (h : x ∈ schedule I U V f) : exchange x ∈ schedule I V U f :=
  (scheduled (x := exchange x)).mpr ((scheduled (x := x)).mp h)

namespace Config
variable (G : Config s)

def reflect : Config s :=
  ⟨G.copies,G.zx,G.yz,G.xy,Shape.reflect ∘ G.factors⟩

theorem reflect_twice : G.reflect.reflect = G := by
  have h : (Shape.reflect ∘ Shape.reflect ∘ G.factors) = G.factors := by
    funext i
    simp only [Function.comp_apply]
    cases G.factors i with | mk _ _ _ o => cases o <;> rfl
  exact congrArg (Config.mk G.copies G.xy G.yz G.zx) h

theorem reflect_good (x : G.X) (y : G.Y) (z : G.Z) :
    G.reflect.good (exchange x) (exchange z) (exchange y) ↔ G.good x y z := by
  simp only [good,reflect,exchange,Function.comp_apply,Shape.ok_reflect]
  grind

theorem reflect_coeff (x : G.X) (y : G.Y) (z : G.Z) :
    (G.reflect.tensor K).coeff (exchange x) (exchange z) (exchange y) =
      (G.tensor K).coeff x y z := by
  change (if G.reflect.good (exchange x) (exchange z) (exchange y) then (1:K) else 0) =
    (if G.good x y z then 1 else 0)
  simp only [reflect_good]

noncomputable section
open scoped Classical

def swapIn : Restriction (G.reflect.tensor K) (G.tensor K).mirror :=
  ⟨_,route_valid (B := (G.tensor K).mirror) G.reflect.distinct exchange exchange exchange
    (fun _ h => exchange_mem h) (fun _ h => exchange_mem h) (fun _ h => exchange_mem h)
    (fun x _ z _ y _ => G.reflect_coeff x y z)⟩

def swapOut : Restriction (G.tensor K).mirror (G.reflect.tensor K) := by
  have nd : (G.tensor K).mirror.Distinct :=
    ⟨(G.distinct (K := K)).1,(G.distinct (K := K)).2.2,(G.distinct (K := K)).2.1⟩
  exact ⟨_,route_valid (B := G.reflect.tensor K) nd exchange exchange exchange
    (fun _ h => exchange_mem h) (fun _ h => exchange_mem h) (fun _ h => exchange_mem h)
    (fun x _ z _ y _ => (G.reflect_coeff (exchange x) (exchange y) (exchange z)).symm)⟩

end
end Config
end ThinMatmul.MultiState
