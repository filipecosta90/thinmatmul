import VectorBranchFamily

/-!
# Readdressing a packed batch

The two readers recover the dot digit and the polynomial address
separately. The held leg needs the range condition on the schedule
because the packing map is totalized outside that range.
-/
namespace ThinMatmul.IntegralAlgebra.VectorBranch
open MultiTensor (member mem_pair)
open PackedBranch
open Interpolate (Labels Reorders)
open MultiState
open BatchCanonical (Held)
noncomputable section
open Classical
variable {m I D Q V U W s l t p a b c r : ℕ} {hm : 0 < m}

namespace Routing

private theorem subMap {X Y : Type} {xs : List X} {ys : List Y} {d : DecidableEq X}
    (j : Y → X) (ok : ∀ y ∈ ys, j y ∈ xs)
    (inj : ∀ u ∈ ys, ∀ v ∈ ys, j u = j v → u = v) :
    Route xs ys (fun y => @MultiTensor.delta X (K hm) _ d (j y)) :=
  ⟨j,ok,inj,fun _ _ => same_delta _ _⟩

private theorem injMap {X Y : Type} {xs : List X} {ys : List Y} {d : DecidableEq X}
    (j : Y → X) (ok : ∀ y ∈ ys, j y ∈ xs) (inj : Function.Injective j) :
    Route xs ys (fun y => @MultiTensor.delta X (K hm) _ d (j y)) :=
  subMap j ok (fun _ _ _ _ e => inj e)

theorem readHeld_inj : Function.Injective (readHeld (s:=s) (a:=a) (I:=I)) := by
  intro x y e
  refine Prod.ext ?_ (congrArg Prod.fst e)
  exact funext fun i => Fin.ext (congrFun (congrArg Prod.snd e) i)

theorem readOld_inj (room : Q*(p+1)^s ≤ V) :
    Function.Injective (readOld (I:=I) (b:=b) room) := by
  intro x y e
  obtain ⟨e₁,e₂,e₃⟩ := Prod.mk.inj e |>.imp_right (fun h => Prod.mk.inj h)
  obtain ⟨e₂,e₄⟩ := (digit_eq room _ _ _ _).mp e₂
  exact Prod.ext (funext fun i => Prod.ext (congrFun e₄ i) (Fin.ext (congrFun e₃ i)))
    (Prod.ext e₁ e₂)

theorem take (I a b r : ℕ) (room : Q*(p+1)^s ≤ V) :
    Routing (PackedBranch.take (K hm) I a b r room) := by
  simp only [Routing,PackedBranch.take,MultiTensor.route]
  exact ⟨injMap readHeld (fun x _ => held_mem.mpr fun i => (x.1 i).isLt) readHeld_inj,
    injMap (readOld room) (fun y _ => old_member room y) (readOld_inj room),
    injMap (readOld room) (fun z _ => old_member room z) (readOld_inj room)⟩

variable {v w : Labels s} {π : Fin s → Fin s}

theorem unpackX_inj (perm : Reorders π) {x y : Held I s}
    (hx : ∀ i, x.2 i < a+1) (hy : ∀ i, y.2 i < a+1)
    (e : unpackX π a x = unpackX π a y) : x = y := by
  refine Prod.ext (congrArg Prod.snd e) ?_
  funext i
  obtain ⟨j,rfl⟩ := onto perm i
  simpa [unpackX,hx,hy] using congrArg (fun z => (z.1 j).val) e

theorem unpackY_inj (perm : Reorders π) (fit : D ≤ (positions Q p v).length) :
    Function.Injective (unpackY (I:=I) π fit) := by
  intro x y e
  have e₁ := congrArg (fun z => z.2.1) e
  have e₂ := (index_iff fit x.2.1 y.2.1).mp
    (Prod.ext (congrArg (fun z => z.2.2) e) (congrArg (fun z => z.1.1) e))
  refine Prod.ext e₁ (Prod.ext e₂ ?_)
  funext i
  obtain ⟨j,rfl⟩ := onto perm i
  exact congrArg (fun z => z.1.2 j) e

theorem give (I a b c : ℕ) (perm : Reorders π) (eq : v = w ∘ π)
    (fit : D ≤ (positions Q p v).length) :
    Routing (PackedBranch.give (K hm) I a b c π perm eq fit) := by
  simp only [Routing,PackedBranch.give,MultiTensor.route]
  exact ⟨subMap (unpackX π a) (fun _ _ => mem_pair (Panel.indices_cover ..) (List.mem_finRange _))
      (fun _ hx _ hy => unpackX_inj perm (held_mem.mp hx) (held_mem.mp hy)),
    injMap (unpackY π fit) (fun y h => unpackY_mem π fit eq _ y (member (member h).2).2)
      (unpackY_inj perm fit),
    injMap (unpackY π fit) (fun z h => unpackY_mem π fit eq _ z (member (member h).2).2)
      (unpackY_inj perm fit)⟩

theorem isolate (δ : Split s l t) (f : MultiState.Block l) (g : Fin t → Shape) (I U V W : ℕ) :
    Routing (δ.isolate (K:=K hm) f g I U V W) := by
  simp only [Routing,Split.isolate,MultiTensor.route]
  refine ⟨injMap δ.combineX ?_ (Function.LeftInverse.injective δ.backX),
    injMap δ.combineY ?_ (Function.LeftInverse.injective δ.backY),
    injMap δ.combineZ ?_ (Function.LeftInverse.injective δ.backZ)⟩
  · intro x hx
    apply (δ.memX f g (K:=K hm)).mp
    erw [δ.backX x]; exact hx
  · intro y hy
    apply (δ.memY f g (K:=K hm)).mp
    erw [δ.backY y]; exact hy
  · intro z hz
    apply (δ.memZ f g (K:=K hm)).mp
    erw [δ.backZ z]; exact hz

theorem restore (δ : Split s l t) (f : MultiState.Block l) (g : Fin t → Shape) (I U V W : ℕ) :
    Routing (δ.restore (K:=K hm) f g I U V W) := by
  simp only [Routing,Split.restore,MultiTensor.route]
  refine ⟨injMap δ.separateX (fun _ => (δ.memX f g).mpr) ?_,
    injMap δ.separateY (fun _ => (δ.memY f g).mpr) ?_,
    injMap δ.separateZ (fun _ => (δ.memZ f g).mpr) ?_⟩
  · exact Function.LeftInverse.injective (g:=δ.combineX) (fun x => by
      change Coord I U W s at x; simp [Split.combineX,Split.separateX])
  · exact Function.LeftInverse.injective (g:=δ.combineY) (fun y => by
      change Coord I V U s at y; simp [Split.combineY,Split.separateY])
  · exact Function.LeftInverse.injective (g:=δ.combineZ) (fun z => by
      change Coord I W V s at z; simp [Split.combineZ,Split.separateZ])

theorem exchange_inj : Function.Injective (exchange (I:=I) (U:=U) (V:=V) (s:=s)) :=
  Function.LeftInverse.injective (g:=exchange) (fun _ => rfl)

theorem swapIn (G : Config s) : Routing (G.swapIn (K:=K hm)) := by
  simp only [Routing,Config.swapIn,MultiTensor.route]
  exact ⟨injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj⟩

theorem swapOut (G : Config s) : Routing (G.swapOut (K:=K hm)) := by
  simp only [Routing,Config.swapOut,MultiTensor.route]
  exact ⟨injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj,
    injMap exchange (fun _ h => exchange_mem h) exchange_inj⟩

theorem wire_inj (ac : a ≤ c) (bd : b ≤ D) (perm : Reorders π) :
    Function.Injective (wire (I:=I) ac bd π) := by
  intro x y e
  have fst := congrArg Prod.fst e
  refine Prod.ext fst (Prod.ext ((cast_eq ac _ _).mp
    (congrArg (fun z => z.2.1) e)) (Prod.ext ((cast_eq bd _ _).mp
      (congrArg (fun z => z.2.2.1) e)) ?_))
  funext i
  obtain ⟨j,rfl⟩ := onto perm i
  exact congrArg (fun z => z.2.2.2 j) e

theorem roots {S T : PackedBranch.Dots} {F G : Shapes s} (I : ℕ) (fit : Fits T S)
    (perm : Reorders π) (eq : F = G ∘ π) :
    Routing (routeRoots (K hm) I fit perm eq) := by
  simp only [Routing,routeRoots,MultiTensor.route]
  exact ⟨injMap (wire (fit 2) (fit 1) π) (fun _ => wire_mem _ _ eq Shape.x) (wire_inj _ _ perm),
    injMap (wire (fit 0) (fit 2) π) (fun _ => wire_mem _ _ eq Shape.y) (wire_inj _ _ perm),
    injMap (wire (fit 1) (fit 0) π) (fun _ => wire_mem _ _ eq Shape.z) (wire_inj _ _ perm)⟩

end Routing
end
end ThinMatmul.IntegralAlgebra.VectorBranch
