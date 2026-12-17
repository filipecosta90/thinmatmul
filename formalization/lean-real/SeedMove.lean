import SeedDecision
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
namespace ThinMatmul.ChainRows.Arrays.Mover
open IntegralAlgebra (K)
open scoped ThinMatmul.ChainRows.MoverEq
open MultiTensor (Restriction)
open MultiState (Split Shape Coord Config)
open PackedBranch (Shapes Dots config times)
open PackedFourier (leftover pack unpack portion)
open GroupSize (Regular Positive xs ys zs)
variable {m n d C P Q B s l t I J : ℕ} {hm : 0 < m}
  {V A D U : Dots} {F G : Shapes l} {E : Shapes t}
  {r : Arrays (K hm)} [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z] {w : Limit}

private theorem trim_inj {i j k u v : ℕ} (a : u ≤ j) (b : v ≤ k) :
    Function.Injective (PackedBranch.wire (I:=i) a b (id : Fin s → Fin s)) := by
  intro x y h
  simpa only [PackedBranch.wire,Prod.ext_iff,PackedBranch.cast_eq,Function.comp_id] using h

def trim (fit : PackedBranch.Fits A V)
    (i : r.Placed ((config I V F).tensor (K hm))) (j : r.Placed ((config I A F).tensor (K hm))) :
    {u : Triple r P Q // Runs u n d C B wiring i j (PackedBranch.trim (K hm) I F fit)} :=
  by
  have nd := Config.distinct (config I A F) (K:=K hm)
  let x := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=P) (B:=B) (matrix:=r.track) r.sx i.x j.x nd.1 _ (trim_inj (fit 2) (fit 1))
  let y := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sy i.y j.y nd.2.1 _ (trim_inj (fit 0) (fit 2))
  let z := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sz i.z j.z nd.2.2 _ (trim_inj (fit 1) (fit 0))
  exact ⟨⟨x.val,y.val,z.val⟩,adjust (e':=Classical.typeDecidableEq _) x.property,adjust (e':=Classical.typeDecidableEq _) y.property,adjust (e':=Classical.typeDecidableEq _) z.property⟩

variable (π : Split s l t)

private theorem pack_inj {a b c d : ℕ} :
    Function.Injective (pack π (I:=I) (a:=a) (b:=b) (c:=c) (d:=d)) :=
  Function.LeftInverse.injective (PackedFourier.unpack_pack π)

private theorem unpack_inj {a b c d : ℕ} :
    Function.Injective (unpack π (I:=I) (a:=a) (b:=b) (c:=c) (d:=d)) := by
  apply Function.LeftInverse.injective (g:=pack π)
  intro x
  simp [unpack,pack]

def isolate
    (i : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm)))
    (j : r.Placed (portion (K hm) I A U F E)) :
    {u : Triple r P Q // Runs u n d C B wiring i j (PackedFourier.isolate π I A U F E)} := by
  have nd := (Config.distinct (config I A F) (K:=K hm)).prod (Config.distinct (config 1 U E))
  let x := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=P) (B:=B) (matrix:=r.track) r.sx i.x j.x nd.1 _ (pack_inj π)
  let y := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sy i.y j.y nd.2.1 _ (pack_inj π)
  let z := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sz i.z j.z nd.2.2 _ (pack_inj π)
  exact ⟨⟨x.val,y.val,z.val⟩,adjust (e':=Classical.typeDecidableEq _) x.property,adjust (e':=Classical.typeDecidableEq _) y.property,adjust (e':=Classical.typeDecidableEq _) z.property⟩

def restore
    (i : r.Placed (portion (K hm) I A U F E))
    (j : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm))) :
    {u : Triple r P Q // Runs u n d C B wiring i j (PackedFourier.restore π I A U F E)} := by
  have nd := Config.distinct (config I (times U A) (π.join F E)) (K:=K hm)
  let x := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=P) (B:=B) (matrix:=r.track) r.sx i.x j.x nd.1 _ (unpack_inj π)
  let y := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sy i.y j.y nd.2.1 _ (unpack_inj π)
  let z := send (hm:=hm) (n:=n) (d:=d) (C:=C) (P:=Q) (B:=B) (matrix:=false) r.sz i.z j.z nd.2.2 _ (unpack_inj π)
  exact ⟨⟨x.val,y.val,z.val⟩,adjust (e':=Classical.typeDecidableEq _) x.property,adjust (e':=Classical.typeDecidableEq _) y.property,adjust (e':=Classical.typeDecidableEq _) z.property⟩

theorem active_pos (h : Positive (config J (times U D) (π.join G E))) :
    Positive (config J D G) := by
  refine ⟨h.copies,Nat.pos_of_mul_pos_left h.xy,Nat.pos_of_mul_pos_left h.yz,
    Nat.pos_of_mul_pos_left h.zx,?_⟩
  intro i
  have z := h.live (π.pos (.inl i))
  simpa only [config,Split.join,π.at_pos,Sum.elim_inl] using z

theorem down {a b c x y z : ℕ} (h : a ≤ x ∧ b ≤ y ∧ c ≤ z)
    {j k l m n : ℕ} (up : j*x ≤ l ∧ k*y ≤ m ∧ k*z ≤ n) :
    j*a ≤ l ∧ k*b ≤ m ∧ k*c ≤ n :=
  ⟨(Nat.mul_le_mul_left _ h.1).trans up.1,(Nat.mul_le_mul_left _ h.2.1).trans up.2.1,
    (Nat.mul_le_mul_left _ h.2.2).trans up.2.2⟩

omit [DecidableEq r.X] [DecidableEq r.Y] [DecidableEq r.Z] in
theorem place_part
    (i : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm))) :
    r.fits (portion (K hm) I A U F E) := by
  have fits := i.fits (Config.distinct _)
  obtain ⟨x,y,z⟩ := GroupSize.portion_eq (K hm) π I A U F E
  exact down ⟨x.le,y.le,z.le⟩ fits

end ThinMatmul.ChainRows.Arrays.Mover
