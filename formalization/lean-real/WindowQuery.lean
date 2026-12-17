import WindowAllocate
import ChainStageLoad
set_option maxHeartbeats 500000
set_option maxRecDepth 4200
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_cut cut_inj)
open PackedHistory (History Batch)
open PackedBranch (cut)
open IntegralLayers (raw)
open Panel (total total_congr)
open SingleRun.Spare (reserved)
open ColumnX (padded)
variable {m n D C P B d : ℕ} {hm : 0 < m} {l r : List Batch}
  {A S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {u v : Limit}

open MultiTensor (delta)
open Panel (total_zero)
open Lean.Grind (Semiring CommSemiring)

structure Query (Y Z : Type) (l : List Batch) where
  hist : Z → History l
  addr : Z → Y
  test : Z → Bool

namespace Query
variable (u' : Query Y Z l) (w : Mask hm l ys zs)

structure Correct : Prop where
  hist : u'.hist = w.hist
  addr : u'.addr = w.addr
  mark : ∀ z, u'.test z = true ↔ w.mark z ≠ 0

def rank (zs : List Z) : History l :=
  ((zs.find? u'.test).map u'.hist).getD (seed l)

variable {u' w} (h : Correct u' w)
include h in
theorem ready (z : Z) (hz : z ∈ zs) (nz : w.mark z ≠ 0) :
    Fixed 0 (u'.rank zs) (w.hist z) := by
  unfold rank
  cases e : zs.find? u'.test with
  | none =>
    have no := List.find?_eq_none.mp e z hz
    simp [(h.mark z).mpr nz] at no
  | some i =>
    have yes := (h.mark i).mp (List.find?_some e)
    rw [h.hist]
    exact (w.same i z yes nz).1

open scoped Classical in
noncomputable def chosen (h : Correct u' w) (z : Z) (hz : z ∈ zs) :
    Selected 0 (u'.rank zs) :=
  if nz : w.mark z ≠ 0 then ⟨w.hist z, ready h z hz nz⟩
  else ⟨u'.rank zs, fixed_refl _⟩

variable (u') (zs) [DecidableEq Y]

def query (r : Selected 0 (u'.rank zs)) (y : On ys) : Option (On zs) :=
  zs.attach.find? (fun z => u'.test z.val &&
    decide (u'.hist z.val = r.val) && decide (u'.addr z.val = y.val))

variable {zs u'}
include h in
theorem query_eq (r : Selected 0 (u'.rank zs)) (y : On ys) (z : On zs) :
    u'.query zs r y = some z ↔ w.mark z.val ≠ 0 ∧ chosen h z.val z.property = r ∧ w.addr z.val = y.val := by
  let p := fun i : On zs => u'.test i.val &&
    decide (u'.hist i.val = r.val) && decide (u'.addr i.val = y.val)
  have iff (i : On zs) : p i = true ↔ w.mark i.val ≠ 0 ∧
      chosen h i.val i.property = r ∧ w.addr i.val = y.val := by
    simp only [p,Bool.and_eq_true,decide_eq_true_eq,h.mark,h.hist,h.addr,and_assoc]
    by_cases yes : w.mark i.val ≠ 0
    · simp only [chosen,dite_eq_left yes,Subtype.ext_iff]
    · simp [yes]
  change zs.attach.find? p = some z ↔ _
  cases e : zs.attach.find? p with
  | none =>
    have no := List.find?_eq_none.mp e z (List.mem_attach ..)
    rw [← iff]
    simp [no]
  | some i =>
    have hit := (iff i).mp (List.find?_some e)
    constructor
    · rintro e
      exact Option.some.inj e ▸ hit
    · rintro ⟨a,b,c⟩
      have same := congrArg Subtype.val (hit.2.1.trans b.symm)
      simp only [chosen,dite_eq_left hit.1,dite_eq_left a] at same
      exact congrArg some (Subtype.ext ((w.same _ _ hit.1 a).2 same (hit.2.2.trans c.symm)))

open Mask (pulse)
open scoped Classical
include h in
theorem pulse_at (z : Z) (hz : z ∈ zs) (c : K hm)
    (r : Selected 0 (u'.rank zs)) (y : On ys) :
    pulse z c (u'.query zs r y) =
      one (chosen h z hz) r (delta (w.addr z) y.1 * (w.mark z * c)) := by
  have iff := query_eq h r y ⟨z,hz⟩
  by_cases hit : u'.query zs r y = some ⟨z,hz⟩
  · obtain ⟨nz,he,hv⟩ := iff.mp hit
    simp only [hit,pulse,Option.elim_some,ite_true,one,delta,ite_eq_left he,
      ite_eq_left hv,(w.bit z).resolve_left nz,Lean.Grind.Semiring.one_mul]
  have zero : pulse z c (u'.query zs r y) = 0 := by
    cases e : u'.query zs r y with
    | none => rfl
    | some i =>
      have ne : i.1 ≠ z := fun eq => hit (e.trans (congrArg some (Subtype.ext eq)))
      exact ite_eq_right ne
  rw [zero]
  unfold one delta
  split
  · rename_i he
    split
    · rename_i hv
      have h : w.mark z = 0 := Classical.byContradiction fun nz => hit (iff.mpr ⟨nz,he,hv⟩)
      rw [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
    · rw [Lean.Grind.Semiring.zero_mul]
  · rfl

include h in
theorem pulse_output (nd : ys.Nodup) (F : History l → Y → X → K hm)
    (x : X) (z : Z) (hz : z ∈ zs) (c : K hm) :
    total ys (fun y => delta (w.addr z) y * (w.mark z * c) * F (chosen h z hz).val y x) =
      F (w.hist z) (w.addr z) x * (w.mark z * c) := by
  by_cases hit : w.mark z ≠ 0
  · simp only [chosen,dite_eq_left hit]
    refine Eq.trans ?_ (MultiTensor.pick ys nd _ (w.valid z hz)
      (fun y => F (w.hist z) y x * (w.mark z * c)))
    exact total_congr _ (fun _ _ => by grind)
  · simp only [not_ne_iff.mp hit,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,total_zero]



end Query
end ThinMatmul.ChainRows.Prefix
