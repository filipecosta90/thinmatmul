import ThinMatmul.PackedFourierReserve
import ThinMatmul.MultiRepeat
import ThinMatmul.Descent

/-! Isolate the active run and one loan from each dot. Every other
root and every unused dot digit stays unchanged through the group. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor
open MultiState (Split Coord Config Shape schedule)
open PackedBranch (Dots Shapes config times trim)
open Copies (combine major minor)
open MultiTerminal (width_pos split_iff)
universe u
variable {K : Type u} [CommRing K] {s l r I J a b c d : Nat}
  {A B D V : Dots} {F G : Shapes l} {E : Shapes r}
variable (π : Split s l r)

def unpack (x : Coord I (c*a) (d*b) s) : Coord I a b l × Coord 1 c d r :=
  ((x.1,minor (width_pos x.2.1) x.2.1,minor (width_pos x.2.2.1) x.2.2.1,
    π.first x.2.2.2),
   (0,major (width_pos x.2.1) x.2.1,major (width_pos x.2.2.1) x.2.2.1,
    π.last x.2.2.2))

def pack (x : Coord I a b l × Coord 1 c d r) : Coord I (c*a) (d*b) s :=
  (x.1.1,combine x.2.2.1 x.1.2.1,combine x.2.2.2.1 x.1.2.2.1,
    π.join x.1.2.2.2 x.2.2.2.2)

theorem unpack_pack (x : Coord I a b l × Coord 1 c d r) : unpack π (pack π x) = x := by
  have e : x.2.1 = 0 := by omega
  simp [unpack,pack,e,Prod.ext_iff]

theorem unpack_mem (f : Shape → Nat) (x : Coord I (c*a) (d*b) s) :
    x ∈ schedule I (c*a) (d*b) (f ∘ π.join F E) ↔
    unpack π x ∈ PackedDigit.cross (schedule I a b (f ∘ F)) (schedule 1 c d (f ∘ E)) := by
  rw [MultiState.scheduled]
  simp only [Function.comp_apply,π.bounds]
  exact ⟨fun h => mem_pair (MultiState.scheduled.mpr h.1) (MultiState.scheduled.mpr h.2),
    fun h => ⟨MultiState.scheduled.mp (member h).1,MultiState.scheduled.mp (member h).2⟩⟩

theorem pack_mem (f : Shape → Nat) (x : Coord I a b l × Coord 1 c d r)
    (h : x ∈ PackedDigit.cross (schedule I a b (f ∘ F)) (schedule 1 c d (f ∘ E))) :
    pack π x ∈ schedule I (c*a) (d*b) (f ∘ π.join F E) := by
  rw [unpack_mem,unpack_pack]
  exact h

def portion (K : Type u) [CommRing K] (I : Nat) (A D : Dots) (F : Shapes l) (E : Shapes r) :=
  ((config I A F).tensor K).prod ((config 1 D E).tensor K)

theorem separated (F : Shapes l) (E : Shapes r)
    (x : (config I (times D A) (π.join F E)).X)
    (y : (config I (times D A) (π.join F E)).Y)
    (z : (config I (times D A) (π.join F E)).Z) :
    (portion K I A D F E).coeff (unpack π x) (unpack π y) (unpack π z) =
      ((config I (times D A) (π.join F E)).tensor K).coeff x y z := by
  simp only [portion,Tensor.prod,config,Config.tensor,Config.good,times,unpack,
    π.check,split_iff y.2.1 z.2.2.1,split_iff x.2.1 y.2.2.1,split_iff z.2.1 x.2.2.1]
  grind

noncomputable section
open scoped Classical

def isolate (I : Nat) (A D : Dots) (F : Shapes l) (E : Shapes r) :
    Restriction ((config I (times D A) (π.join F E)).tensor K) (portion K I A D F E) := by
  refine ⟨_,route_valid (B:=portion K I A D F E)
    (Config.distinct (config I (times D A) (π.join F E)))
    (pack π) (pack π) (pack π) (pack_mem π Shape.x) (pack_mem π Shape.y) (pack_mem π Shape.z) ?_⟩
  intro x _ y _ z _
  exact (separated (K:=K) (A:=A) (D:=D) (I:=I) π F E
    (pack π x) (pack π y) (pack π z)).symm.trans
      (by rw (config := {transparency := .default}) [unpack_pack,unpack_pack,unpack_pack])

def restore (I : Nat) (A D : Dots) (F : Shapes l) (E : Shapes r) :
    Restriction (portion K I A D F E) ((config I (times D A) (π.join F E)).tensor K) :=
  ⟨_,route_valid (A:=portion K I A D F E)
    (B:=(config I (times D A) (π.join F E)).tensor K)
    ((Config.distinct _).prod (Config.distinct _)) (unpack π) (unpack π) (unpack π)
    (fun x => (unpack_mem π Shape.x x).mp) (fun y => (unpack_mem π Shape.y y).mp)
    (fun z => (unpack_mem π Shape.z z).mp)
    (fun x _ y _ z _ => separated (A:=A) (D:=D) π F E x y z)⟩

def leftover (V A : Dots) : Dots := fun i => V i / A i

def carry (E : Shapes r) (V : Dots)
    (f : Restriction ((config I A F).tensor K) ((config J B G).tensor K)) :
    Restriction ((config I V (π.join F E)).tensor K)
      ((config J (times (leftover V A) B) (π.join G E)).tensor K) :=
  let D := leftover V A
  let take := trim K I (π.join F E) (B:=times D A) (A:=V) (fun _ => Nat.div_mul_le_self ..)
  (((take.thenDo (isolate π I A D F E)).thenDo
    (f.keep (Config.distinct (config 1 D E)))).thenDo (restore π J B D G E))

end
end ThinMatmul.PackedFourier
