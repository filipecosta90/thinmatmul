import ChainCarryActive
import GroupSizeCarry

/-! A group acts on some roots and one digit of each incident dot.
The other indices stay fixed. Cropping, isolating and restoring the
active roots cost one wiring step each. -/
namespace ThinMatmul.ChainRows.Arrays
open IntegralAlgebra (K)
open MultiTensor (Restriction)
open MultiState (Split Shape Coord Config)
open PackedBranch (Shapes Dots config times)
open PackedFourier (leftover pack unpack portion)
open GroupSize (Regular Positive xs ys zs)
noncomputable section
open scoped Classical
variable {m n d C P Q B s l t I J : ℕ} {hm : 0 < m}
  {V A D U : Dots} {F G : Shapes l} {E : Shapes t}
  {r : Arrays (K hm)} {w : Limit}

private theorem trim_inj {i j k u v : ℕ} (a : u ≤ j) (b : v ≤ k) :
    Function.Injective (PackedBranch.wire (I:=i) a b (id : Fin s → Fin s)) := by
  intro x y h
  simpa only [PackedBranch.wire,Prod.ext_iff,PackedBranch.cast_eq,Function.comp_id] using h

theorem trim (fit : PackedBranch.Fits A V)
    (i : r.Placed ((config I V F).tensor (K hm))) (j : r.Placed ((config I A F).tensor (K hm))) :
    Computes n d C P Q B wiring i j (PackedBranch.trim (K hm) I F fit) :=
  ⟨route _ _ _ (Config.distinct (config I A F) (K:=K hm)).1 _ (trim_inj (fit 2) (fit 1)),
   route _ _ _ (Config.distinct (config I A F) (K:=K hm)).2.1 _ (trim_inj (fit 0) (fit 2)),
   route _ _ _ (Config.distinct (config I A F) (K:=K hm)).2.2 _ (trim_inj (fit 1) (fit 0))⟩

variable (π : Split s l t)

private theorem pack_inj {a b c d : ℕ} :
    Function.Injective (pack π (I:=I) (a:=a) (b:=b) (c:=c) (d:=d)) :=
  Function.LeftInverse.injective (PackedFourier.unpack_pack π)

private theorem unpack_inj {a b c d : ℕ} :
    Function.Injective (unpack π (I:=I) (a:=a) (b:=b) (c:=c) (d:=d)) := by
  apply Function.LeftInverse.injective (g:=pack π)
  intro x
  simp [unpack,pack]

theorem isolate
    (i : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm)))
    (j : r.Placed (portion (K hm) I A U F E)) :
    Computes n d C P Q B wiring i j (PackedFourier.isolate π I A U F E) := by
  have nd := (Config.distinct (config I A F) (K:=K hm)).prod (Config.distinct (config 1 U E))
  exact ⟨route _ _ _ nd.1 _ (pack_inj π),route _ _ _ nd.2.1 _ (pack_inj π),
    route _ _ _ nd.2.2 _ (pack_inj π)⟩

theorem restore
    (i : r.Placed (portion (K hm) I A U F E))
    (j : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm))) :
    Computes n d C P Q B wiring i j (PackedFourier.restore π I A U F E) := by
  have nd := Config.distinct (config I (times U A) (π.join F E)) (K:=K hm)
  exact ⟨route _ _ _ nd.1 _ (unpack_inj π),route _ _ _ nd.2.1 _ (unpack_inj π),
    route _ _ _ nd.2.2 _ (unpack_inj π)⟩

private theorem active_pos (h : Positive (config J (times U D) (π.join G E))) :
    Positive (config J D G) := by
  refine ⟨h.copies,Nat.pos_of_mul_pos_left h.xy,Nat.pos_of_mul_pos_left h.yz,
    Nat.pos_of_mul_pos_left h.zx,?_⟩
  intro i
  have z := h.live (π.pos (.inl i))
  simpa only [config,Split.join,π.at_pos,Sum.elim_inl] using z

private theorem down {a b c x y z : ℕ} (h : a ≤ x ∧ b ≤ y ∧ c ≤ z)
    {j k l m n : ℕ} (up : j*x ≤ l ∧ k*y ≤ m ∧ k*z ≤ n) :
    j*a ≤ l ∧ k*b ≤ m ∧ k*c ≤ n :=
  ⟨(Nat.mul_le_mul_left _ h.1).trans up.1,(Nat.mul_le_mul_left _ h.2.1).trans up.2.1,
    (Nat.mul_le_mul_left _ h.2.2).trans up.2.2⟩

private theorem place_part
    (i : r.Placed ((config I (times U A) (π.join F E)).tensor (K hm))) :
    r.fits (portion (K hm) I A U F E) := by
  have fits := i.fits (Config.distinct _)
  obtain ⟨x,y,z⟩ := GroupSize.portion_eq (K hm) π I A U F E
  exact down ⟨x.le,y.le,z.le⟩ fits

theorem carry (E : Shapes t) (V : Dots)
    (f : Restriction ((config I A F).tensor (K hm)) ((config J D G).tensor (K hm)))
    (i : r.Placed ((config I V (π.join F E)).tensor (K hm)))
    (j : r.Placed ((config J (times (leftover V A) D) (π.join G E)).tensor (K hm)))
    (hX : ℕ)
    (space : hX * (xs (config I V (π.join F E))).length ≤ r.sx.size ∧
      r.h * (ys (config I V (π.join F E))).length ≤ r.sy.size ∧
      r.h * (zs (config I V (π.join F E))).length ≤ r.sz.size)
    (reg : Regular (π.join G E))
    (pos : Positive (config J (times (leftover V A) D) (π.join G E)))
    (hf : r.Active n d C P Q B hX w f) :
    Computes n d C P Q B (wiring+wiring+w+wiring) i j (PackedFourier.carry π E V f) := by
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
  let a := r.positions _ cut
  let b := r.positions (portion (K hm) I A U F E) le
  let c := r.positions _ (place_part π j)
  have kept := hf.keep f (Config.distinct (config 1 U E)) b c room size
  exact (((trim fit i a).seq (isolate π a b)).seq kept).seq (restore π c j)

end
end ThinMatmul.ChainRows.Arrays
