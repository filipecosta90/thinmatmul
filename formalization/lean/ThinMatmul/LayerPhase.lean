import ThinMatmul.LayerBatch

/-!
# A single pass over reserved copies

A pass applies the same square matrix in every digit, allowing
copy-dependent input masks, crops, and an arbitrary reindexing on
either side. Its specification is a finite sum. The reserve is
absent from the specification and added by the implementation.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.Interpolate
universe u
variable {K : Type u} [Field K] {I J T : Type} {P N t d h W : Nat}

structure Codec (I J : Type) where
  to : I → J
  back : J → I
  recover : ∀ i, back (to i) = i

def reserve [DecidableEq T] (s : Schedule T) (base : T) (ok : t*s.size ≤ h^d)
    (ht : 0 < t) : Codec (Fin t × T) (Word d (Fin h)) := by
  let l := indices (Schedule.fin h) d
  have size : l.length = h^d := by rw [indices_size,Schedule.size_fin]
  let w := Layout.ofSchedule ((Schedule.fin t).pair s)
    (N := l.length) (by rw [Schedule.size_pair,Schedule.size_fin,size]; exact ok)
  have lt (y : Word d (Fin h)) : l.idxOf y < l.length :=
    List.idxOf_lt_length_of_mem (indices_cover _ _)
  refine ⟨fun i => l[(w.put i).val],fun y =>
    (w.get ⟨l.idxOf y,lt y⟩).getD (⟨0,ht⟩,base),?_⟩
  intro i
  have nd : l.Nodup := indices_nodup _ (List.nodup_finRange _) d
  have e : (⟨l.idxOf l[(w.put i).val],lt _⟩ : Fin l.length) = w.put i :=
    Fin.ext (nd.idxOf_getElem _ _)
  rw [e,w.read]
  rfl

def Job.increase (j : Job K I h) (hp : h ≤ P) : Job K I P where
  h := j.h
  factors := j.factors
  data := ⟨j.data.eq, fun i hi => Nat.le_trans (j.data.size i hi) hp⟩
  location := j.location
  load := j.load
  save := j.save

structure Pass (K : Type u) [Field K] (I J : Type) where
  T : Type
  [eq : DecidableEq T]
  enumeration : Schedule T
  base : T
  p : Nat
  d : Nat
  m : Nat
  M : Power.Square K p
  place : T → Word d (Fin m) → Word d (Fin p)
  inj : ∀ z, Function.Injective (place z)
  keep : T → Word d (Fin m) → Bool
  source : T → Word d (Fin m) → I
  pick : J → T × Word d (Fin p)

attribute [instance] Pass.eq

namespace Pass

variable (a : Pass K I J)

def eval (v : I → K) (j : J) :=
  let z := a.pick j
  total (indices (Schedule.fin a.m) a.d) fun i =>
    prod (fun b => a.M.mat (z.2 b) (a.place z.1 i b)) *
    (if a.keep z.1 i then v (a.source z.1 i) else 0)

def Fits (t N P W : Nat) : Prop :=
  a.p ≤ P ∧ a.d ≤ W ∧ ∃ h, t*a.enumeration.size ≤ h^a.d ∧ ((h+1)*a.p)^a.d ≤ N

/-- There is no divisibility assumption on the number of reserved
copies. Unused addresses can repeat the first copy. -/
theorem implement (ht : 0 < t) (room : a.Fits t N P W) (src : Fin t → I → Fin N) :
    ∃ (op : Action K (Fin N) P) (dst : Fin t → J → Fin N),
      op.width ≤ W ∧ op.slots ≤ N ∧
      ∀ v u j, op.apply v (dst u j) = a.eval (v ∘ src u) j := by
  obtain ⟨hp,hw,h,fit,cap⟩ := room
  let f := reserve a.enumeration a.base fit ht
  let c : Power.Crop a.d h a.m a.p N :=
    ⟨fun y => a.place (f.back y).2, fun y => a.inj (f.back y).2,
     fun y => a.keep (f.back y).2, fun y i => src (f.back y).1 (a.source (f.back y).2 i)⟩
  let j := Power.job a.M c cap
  let dst := fun u b => (Power.outputLayout cap).put (f.to (u,(a.pick b).1),(a.pick b).2)
  refine ⟨.tensor (j.increase hp),dst,?_,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (Power.dimension a.M a.d)) hw
  · exact Nat.le_trans (Nat.le_of_eq (Power.space_eq a.M h a.d)) cap
  intro v u b
  change j.apply v (dst u b) = _
  unfold j dst
  rw [Power.transform]
  simp only [eval,c,f.recover,Function.comp_apply]

end Pass
end ThinMatmul.Layer
