import TiltMeshLoad
import StraightRootsAll
import SeedJoin
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
set_option cleanup.letToHave false
set_option autoImplicit false
namespace ThinMatmul.Aspect.Scale
namespace Engine
open IntegralAlgebra SmoothOrders PackedFourier ChainRows
open IntegralAlgebra.RootSteps (Slot load bound view select_load port wire wire_port slots slots_size ys zs pickY pickZ)
open IntegralAlgebra.BodyColumns (inv power power_raw power_bits inv_bits)
open IntegralAlgebra.BodyColumns.Action (Entry extend extend_bits)
open IntegralLayers (Factor Coeff raw cleared exponent)
open MultiState (Config Shape Leg)
open Interpolate (prod)
open Panel (total total_congr)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s n H p d Q B : ℕ} {hm : 0 < m} {T : Type} {gs : SingleRun.Lists} {w : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m w)


def activeParts : List (Part m) :=
  let h := cap_order R (t:=2^(n+1)) (.inl (by simp [needed]))
  shortParts R.1 (lt_of_lt_of_le (Nat.two_pow_pos _) h.1) h.2.2



def activeStep (hm : 0 < m) (T : Type) (A : RootCells hm s C) (i : Fin s) :
    Factor (extension hm).h (m : E m) (Slot T s C) C where
  exponent := 1
  rows x := {
    main := (x,Coeff.integral _ _ _ 0)
    extra := (List.finRange C).map fun k =>
      ((x.1,Function.update x.2 i k),A i (x.2 i) k)
    fit := by simp }

def activeProgram (hm : 0 < m) (T : Type) (A : RootCells hm s C) (l : List (Fin s)) :=
  l.reverse.map (activeStep hm T A)

def activeEntry (a : Shape) (leg : Leg) (j k : Fin (capacity n)) : Entry R.1 1 :=
  if _ : j.val < (paddedAt w (2^(n+1))) then
    if leg = a.output then
      if h : k.val < (paddedAt w (2^(n+1))) then
        (BodyColumns.inv R.1 (paddedAt w (2^(n+1)))).times
          (power R.1 (activeParts R) ((Fourier.J (⟨k.val,h⟩ : Fin (paddedAt w (2^(n+1))))).val*j.val))
      else Coeff.integral _ _ _ 0
    else (power R.1 (activeParts R) (j.val*k.val)).raise (by decide)
  else Coeff.integral _ _ _ 0

def tab (G : Config s) (leg : Leg) : RootCells R.1 s (capacity n) :=
  fun i => activeEntry R (G.factors i) leg

theorem tab_eq : @rows = @tab := rfl
theorem program_eq : @program = @activeProgram := rfl
attribute [local csimp] tab_eq program_eq

def rootRun (G : Config s)
    (fit : ∀ i, (G.factors i).need ≤ (root R).n)
    (small : ∀ i, (G.factors i).x ≤ (root R).n ∧ (G.factors i).y ≤ (root R).n ∧
      (G.factors i).z ≤ (root R).n)
    (arr : Arrays (K R.1)) [DecidableEq arr.X] [DecidableEq arr.Y] [DecidableEq arr.Z] (h : arr.h = 1) (off : arr.track = false)
    (i : arr.Placed (MultiTensor.diag (K R.1) (G.wires (fun _ => capacity n))))
    (j : arr.Placed (G.tensor (K R.1)))
    (hp : capacity n ≤ Q) (bits : m ≤ 2^B) :
    {t : Arrays.Triple arr Q Q // Arrays.Runs t n d 7 B ⟨s+4,4,s⟩ i j (initial G (fun _ => root R) fit).formula} := by
  have b (leg) (k) := cell_bits R bits (G.factors k) leg
  let rx := loadRun (n:=n) (d:=d) (L:=arr.sx) (U:=G.X) (xs:=xs G) G h i.x j.x (PackedFourier.left G (fun _ => root R)) (pickX G)
    (rows R G .x) hp (capacity_pos n) (b .x)
    (run_left R G (fun k => (small k).1.trans (root R).cap))
  let ry := loadRun (n:=n) (d:=d) (L:=arr.sy) (U:=G.Y) (xs:=ys G) G h i.y j.y (PackedFourier.right G (fun _ => root R)) (pickY G)
    (rows R G .y) hp (capacity_pos n) (b .y)
    (run_right R G (fun k => (small k).2.1.trans (root R).cap))
  let rz := loadRun (n:=n) (d:=d) (L:=arr.sz) (U:=G.Z) (xs:=zs G) G h i.z j.z (PackedFourier.out G (fun _ => root R)) (pickZ G)
    (rows R G .z) hp (capacity_pos n) (b .z)
    (run_out R G (fun k => (small k).2.2.trans (root R).cap))
  refine ⟨⟨rx.val,ry.val,rz.val⟩,?_,ry.property,rz.property⟩
  exact ⟨⟨rx.property.1.depth,rx.property.1.power,rx.property.1.bits,by simp [off]⟩,rx.property.2⟩

end Engine
end ThinMatmul.Aspect.Scale
