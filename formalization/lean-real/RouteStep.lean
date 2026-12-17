import RoutePairs
import RouteReindex
namespace ThinMatmul.LiveCap.Inventory
open PackedBranch (Job Shapes Dots Plan Layout dotU dotW config)
open PackedBranch.Parallel.Test (Raw)
open IntegralAlgebra (K)
open PackedHistory (Rank)
open PackedBranch.Parallel
open scoped Classical
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {j : Job}
  {V : Dots} {P : Type} {I b : ℕ}
  (a : Layout s j) (u : Method (K hm) j) (w : Fin s → ℕ)
  (p : P ≃ Fin b) (e : Input P u w ≃ Fin (V j.batch.held)) (h : Rank j.batch)

open Lean.Grind
open SpareCopies (Vec Op)
open Physical (Step Separate basis)
variable {X : Type}

private theorem one3 {R : Type} [Lean.Grind.CommRing R] :
    (1:R) * 1 * 1 = 1 := by rw [Semiring.mul_one,Semiring.mul_one]

def sourceX (side : j.batch.held = 0)
    (z : (config I ((frame a u w p e).leave a h) (a.next h)).X) :
    (config I V a.start).X :=
  let len (i : Fin 3) (d : i ≠ j.batch.held) :=
    (after_side_eq a u w p e h i d).symm.trans (before_eq a u w p e i d)
  (z.1,Fin.cast (len 2 (by omega)) z.2.1,Fin.cast (len 1 (by omega)) z.2.2.1,z.2.2.2)

theorem sourceX_mem (side : j.batch.held = 0)
    (z : (config I ((frame a u w p e).leave a h) (a.next h)).X)
    (hz : z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h)) :
    sourceX a u w p e h side z ∈ Flow.rows I V a.start := by
  apply MultiState.scheduled.mpr
  intro k
  change z.2.2.2 k < (a.axes (MultiState.parent j.batch.s j.a j.b j.r) k).x
  rw [boundX a side]
  exact (a.split.bounds (MultiState.parent j.batch.s j.a j.b j.r).active a.rest
    MultiState.Shape.x z.2.2.2).mpr
    ((a.split.bounds (MultiState.child j.a j.b j.c (a.active.labels h)).active a.rest
      MultiState.Shape.x z.2.2.2).mp (fun l =>
      (MultiState.scheduled.mp hz l).trans_eq
        (boundX a side (MultiState.child j.a j.b j.c (a.active.labels h)) l))) k

theorem stepX (side : j.batch.held = 0)
    (addr : (config I V a.start).X → Option X)
    (q : (config I ((frame a u w p e).leave a h) (a.next h)).X → Option X)
    (same : ∀ z ∈ Flow.rows I ((frame a u w p e).leave a h) (a.next h),
      q z = addr (sourceX a u w p e h side z)) :
    Step (Flow.rows I V a.start) (Flow.rows I ((frame a u w p e).leave a h) (a.next h))
      addr q (Test.entry (frame a u w p e) I a h) id := by
  refine Physical.step_id (Flow.nd ..) _ (sourceX_mem a u w p e h side) same ?_
  intro z hz v hv
  obtain ⟨x,y,r,t,i,k,hi,hk,src,dst,mx⟩ := allX a u w p e h side v hv z hz
  by_cases eq : sourceX a u w p e h side z = v
  · subst v
    refine (entryX a u w p e h side y y t t k k hk hk _ z dst dst).trans ?_
    rw [held_dot]
    unfold MultiTensor.delta
    refine Eq.trans ?_ (ite_eq_left rfl).symm
    rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
    exact one3
  · rw [mx]
    unfold MultiTensor.delta
    refine Eq.trans ?_ (ite_eq_right eq).symm
    by_cases hy : y = x
    · subst y
      by_cases ht : t = r
      · subst t
        have ne : k ≠ i := by
          intro same
          subst k
          exact eq (Test.raw_inj (dst.trans src.symm))
        rw [ite_eq_right ne]
        exact Lean.Grind.Semiring.mul_zero _
      · rw [ite_eq_right ht]
        rw [Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.zero_mul]
    · rw [ite_eq_right hy]
      rw [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.zero_mul]


end
end ThinMatmul.LiveCap.Inventory
