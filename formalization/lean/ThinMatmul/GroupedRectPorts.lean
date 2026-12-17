import ThinMatmul.GroupedRectCombineMaps

/-! Reindexing the external ports of a network does not create
additional gates. The input schedule is transported with the map. -/
namespace ThinMatmul.GroupedRect
open Lean.Grind Transpose ScanCircuit
universe w
variable {I J U V : Type} {K : Type w} [CommRing K]

structure Renaming (I U : Type) where
  to : I → U
  back : U → I
  first : ∀ i, back (to i) = i
  second : ∀ u, to (back u) = u

namespace Renaming
variable (a : Renaming I U) (b : Renaming J V)

def schedule (s : Schedule I) : Schedule U :=
  ⟨s.entries.map a.to,fun i => List.mem_map.mpr ⟨a.back i,s.covers _,a.second i⟩⟩

theorem nodup (s : Schedule I) (nd : s.entries.Nodup) : (a.schedule s).entries.Nodup :=
  List.Pairwise.map _ (fun _ _ ne eq => ne (by simpa only [a.first] using congrArg a.back eq)) nd

theorem total (s : Schedule I) (t : Schedule U) (hs : s.entries.Nodup) (ht : t.entries.Nodup)
    (f : U → K) :
    sumOn t.entries f = sumOn s.entries (fun i => f (a.to i)) := by
  have perm := (List.perm_ext_iff_of_nodup ht (a.nodup s hs)).mpr
    (fun _ => ⟨fun _ => (a.schedule s).covers _,fun _ => t.covers _⟩)
  exact (Panel.total_perm f perm).trans (PowerFormula.sum_map ..)

def rename (C : Network K I J) : Network K U V where
  Reg := C.Reg
  eqReg := C.eqReg
  regs := C.regs
  distinct := C.distinct
  inputs := a.schedule C.inputs
  outputs := b.schedule C.outputs
  inDistinct := a.nodup _ C.inDistinct
  outDistinct := b.nodup _ C.outDistinct
  input := C.input ∘ a.back
  output := C.output ∘ b.back
  gates := C.gates

omit [CommRing K] in
theorem cost (C : Network K I J) : (rename a b C).cost = C.cost := by
  simp [Network.cost,rename,schedule,Schedule.size]

theorem eval (C : Network K I J) (X : U → K) (o : V) :
    (rename a b C).eval X o = C.eval (X ∘ a.to) (b.back o) := by
  simp only [Network.eval,rename,scatter,schedule,List.foldl_map,Function.comp_apply,a.first]
  rfl

def swap (I J : Type) : Renaming (I × J) (J × I) :=
  ⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl⟩

open FiniteFormula OuterBlocks
variable {a b x y : Nat}

def pack : Renaming (Grid x y × Grid a b) (Grid (a*x) (b*y)) where
  to i := (Copies.combine i.2.1 i.1.1,Copies.combine i.2.2 i.1.2)
  back j := (unpair j).swap
  first i := by simp [unpair]
  second j := by simp [unpair]

end Renaming
end ThinMatmul.GroupedRect
