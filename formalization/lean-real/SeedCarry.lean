import SeedMove
import SeedUpdates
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

open PackedDigit (cross cross_length)
open MultiTensor (Tensor)
variable {X T : Type} {xs : List X} {us : List T}
private theorem split_fit {n u v b : ℕ} (h : n * (cross xs us).length ≤ b)
    (e : u = us.length) (c : v = xs.length) : n*u*v ≤ b := by
  rw [e,c,Nat.mul_assoc,Nat.mul_comm us.length,← cross_length]
  exact h

variable (π : Split s l t)

@[macro_inline] def exportGroup (E : Shapes t) (V : Dots)
    (f : Restriction ((config I A F).tensor (K hm)) ((config J D G).tensor (K hm)))
    (i : r.Placed ((config I V (π.join F E)).tensor (K hm)))
    (j : r.Placed ((config J (times (leftover V A) D) (π.join G E)).tensor (K hm)))
    (hX : ℕ)
    (space : hX * (GroupSize.xs (config I V (π.join F E))).length ≤ r.sx.size ∧
      r.h * (ys (config I V (π.join F E))).length ≤ r.sy.size ∧
      r.h * (zs (config I V (π.join F E))).length ≤ r.sz.size)
    (reg : Regular (π.join G E))
    (pos : Positive (config J (times (leftover V A) D) (π.join G E)))
    (hf : r.Compiled n d C P Q B hX w f) :
    {t : Triple r P Q // Runs t n d C B (wiring+wiring+w+wiring) i j (PackedFourier.carry π E V f)} := by
  let U := leftover V A
  have fit : PackedBranch.Fits (times U A) V := fun _ => Nat.div_mul_le_self ..
  have size := GroupSize.sizes f (BudgetTransfer.Packed.nonzero hm)
    ((GroupSize.joined ..).mp reg).1 (active_pos π pos)
  have limits := GroupSize.portion_le (K hm) π I V A F E
  have room := down limits space
  have le := down limits (i.fits (Config.distinct _))
  have cut : r.fits ((config I (times U A) (π.join F E)).tensor (K hm)) := by
    obtain ⟨x,y,z⟩ := GroupSize.portion_eq (K hm) π I A U F E
    exact down ⟨x.symm.le,y.symm.le,z.symm.le⟩ le
  let a := allocate r _ cut
  let b := allocate r (portion (K hm) I A U F E) le
  let c := allocate r _ (place_part π j)
  let nd := Config.distinct (config 1 U E) (K:=K hm)
  let x := hf.x _ (split_fit room.1 rfl rfl) size.1 (expand nd.1 b.x) (expand nd.1 c.x)
  let y := hf.y _ (split_fit room.2.1 rfl rfl) size.2.1 (expand nd.2.1 b.y) (expand nd.2.1 c.y)
  let z := hf.z _ (split_fit room.2.2 rfl rfl) size.2.2 (expand nd.2.2 b.z) (expand nd.2.2 c.z)
  let steps : Triple r P Q := ⟨x.val,y.val,z.val⟩
  letI : DecidableEq ((config 1 U E).tensor (K hm)).X := Classical.typeDecidableEq _
  letI : DecidableEq ((config 1 U E).tensor (K hm)).Y := Classical.typeDecidableEq _
  letI : DecidableEq ((config 1 U E).tensor (K hm)).Z := Classical.typeDecidableEq _
  have kept : Runs steps n d C B w b c (f.keep nd) :=
    ⟨(repeatOn nd.1 (p:=b.x) (q:=c.x) x).property,
     (repeatOn nd.2.1 (p:=b.y) (q:=c.y) y).property,
     (repeatOn nd.2.2 (p:=b.z) (q:=c.z) z).property⟩
  let trim' := trim (P:=P) (Q:=Q) (n:=n) (d:=d) (C:=C) (B:=B) fit i a
  let iso := isolate (P:=P) (Q:=Q) (n:=n) (d:=d) (C:=C) (B:=B) π a b
  let end' := restore (P:=P) (Q:=Q) (n:=n) (d:=d) (C:=C) (B:=B) π c j
  exact ⟨((trim'.val.seq iso.val).seq steps).seq end'.val,
    ((trim'.property.seq iso.property).seq kept).seq end'.property⟩

end ThinMatmul.ChainRows.Arrays.Mover
