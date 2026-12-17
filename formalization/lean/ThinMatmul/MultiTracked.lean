import ThinMatmul.MultiRuns
import ThinMatmul.MultiTransport
import ThinMatmul.MultiMirror
import ThinMatmul.MultiTerminal

/-! Track all legs until the final choice of the matrix input X.
This lets rotation and reflection change roles between adjacent jobs. -/
namespace ThinMatmul.MultiState
open Lean.Grind ThinMatmul.MultiTensor
universe u
variable {K : Type u} [Field K] {L P A c e s : Nat} {B C D : Tensor K}

structure Tracked (L P A c : Nat) (g : Restriction B C) : Prop where
  left : Runs L P A c C.xs B.xs g.maps.left
  right : Runs L P A c C.ys B.ys g.maps.right
  out : Runs L P A c C.zs B.zs g.maps.out

namespace Tracked

theorem comp {f : Restriction B C} {g : Restriction C D}
    (h : Tracked L P A c f) (j : Tracked L P A e g) :
    Tracked L P A (e+c) (f.thenDo g) :=
  ⟨j.left.comp h.left,j.right.comp h.right,j.out.comp h.out⟩

theorem cost {f : Restriction B C} (h : Tracked L P A c f) (hc : c ≤ e) :
    Tracked L P A e f :=
  ⟨h.left.weaken (Nat.le_refl _) hc,h.right.weaken (Nat.le_refl _) hc,
   h.out.weaken (Nat.le_refl _) hc⟩

theorem cycle {f : Restriction B C} (h : Tracked L P A c f) : Tracked L P A c f.cycle :=
  ⟨h.right,h.out,h.left⟩
theorem mirror {f : Restriction B C} (h : Tracked L P A c f) : Tracked L P A c f.mirror :=
  ⟨h.left,h.out,h.right⟩

theorem pass [DecidableEq B.X] [DecidableEq B.Y] [DecidableEq B.Z] (nd : B.Distinct) :
    Tracked L P A c (Restriction.pass nd) :=
  ⟨Runs.wire nd.1 id (fun _ _ _ _ e => e),Runs.wire nd.2.1 id (fun _ _ _ _ e => e),
    Runs.wire nd.2.2 id (fun _ _ _ _ e => e)⟩

theorem route [DecidableEq B.X] [DecidableEq B.Y] [DecidableEq B.Z]
    (nd : C.Distinct) (x : C.X → B.X) (y : C.Y → B.Y) (z : C.Z → B.Z)
    (hx : Injects C.xs x) (hy : Injects C.ys y) (hz : Injects C.zs z)
    (h : (MultiTensor.route B C x y z).Valid) :
    Tracked L P A c (B := B) (C := C) ⟨_,h⟩ :=
  ⟨Runs.wire nd.1 x hx,Runs.wire nd.2.1 y hy,Runs.wire nd.2.2 z hz⟩

theorem inject {I J : Type} {l : List I} {f : I → J} (g : J → I) (h : ∀ x, g (f x) = x) :
    Injects l f :=
  fun x _ y _ e => (h x).symm.trans ((congrArg g e).trans (h y))

theorem classic {I J : Type} {u : List I} {v : List J} (nd : u.Nodup) (e : I → J) (h : Injects u e) :
    Runs L P A c u v (fun i j => @MultiTensor.delta J K _ (Classical.typeDecidableEq _) (e i) j) :=
  by classical exact Runs.wire nd e h

theorem swapIn (G : Config s) : Tracked L P A c (G.swapIn (K := K)) := by
  have nd : (G.tensor K).mirror.Distinct :=
    ⟨(G.distinct (K := K)).1,(G.distinct (K := K)).2.2,(G.distinct (K := K)).2.1⟩
  exact ⟨classic nd.1 exchange (inject exchange (fun _ => rfl)),
    classic nd.2.1 exchange (inject exchange (fun _ => rfl)),
    classic nd.2.2 exchange (inject exchange (fun _ => rfl))⟩

theorem swapOut (G : Config s) : Tracked L P A c (G.swapOut (K := K)) := by
  have nd := G.reflect.distinct (K := K)
  exact ⟨classic nd.1 exchange (inject exchange (fun _ => rfl)),
    classic nd.2.1 exchange (inject exchange (fun _ => rfl)),
    classic nd.2.2 exchange (inject exchange (fun _ => rfl))⟩

variable {l r I U V W : Nat} (π : Split s l r) (a : Block l) (b : Fin r → Shape)

theorem isolate : Tracked L P A c (π.isolate (K := K) a b I U V W) := by
  have nd := separated_nd (K := K) I U V W a b
  exact ⟨classic nd.1 π.combineX (inject π.separateX π.backX),
    classic nd.2.1 π.combineY (inject π.separateY π.backY),
    classic nd.2.2 π.combineZ (inject π.separateZ π.backZ)⟩

theorem restore : Tracked L P A c (π.restore (K := K) a b I U V W) := by
  have nd := (π.config I U V W a b).distinct (K := K)
  exact ⟨classic nd.1 π.separateX (inject π.combineX (fun x => by
      change Coord I U W s at x; simp [Split.combineX,Split.separateX]; rfl)),
    classic nd.2.1 π.separateY (inject π.combineY (fun y => by
      change Coord I V U s at y; simp [Split.combineY,Split.separateY]; rfl)),
    classic nd.2.2 π.separateZ (inject π.combineZ (fun z => by
      change Coord I W V s at z; simp [Split.combineZ,Split.separateZ]; rfl))⟩

end Tracked
end ThinMatmul.MultiState
