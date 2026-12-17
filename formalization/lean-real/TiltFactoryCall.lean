import TiltFactoryPlain
import TiltTotal

/-! Replay an individual lookup using its charged entry as the actual
operand of the compiler. The returned value includes both the formula
and the builder of its three integer networks. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000
set_option cleanup.letToHave false
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale
variable {n u v L t q N D M : ℕ}

abbrev CoversSeeds (L D : ℕ) :=
  ∀ n : ℕ, 0 < n → Degree n L (catalogCost L (Flat.scaleCost L)) (D*n)

namespace StationSeed
variable (hl : 184921 ≤ L) (j : Flat.Aspect n t)

private theorem lo : 0 ≤ Grid.point n j.val := by unfold Grid.point; positivity
private theorem hi (hn : 513 ≤ n) : Grid.point n j.val ≤ 1 := by
  unfold Grid.point
  apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr
  rw [one_mul]
  exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.val.isLt)

section Zero
variable (h : Flat.Paid n t L) (q : ℕ) (hq : Φ n ≤ q)

def fromPlain (e : Flat.Entry n)
    (id : e = h.plainAt hl j (Flat.Book.select h.large q hq)) :
    Realized n q L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L)) := by
  let d := Flat.Book.select h.large q hq
  have valid : e.Valid d.val.val (Flat.scaleCost L) L (Grid.point n j.val) := by
    rw [id]
    exact Flat.Header.filled _ ((h.ready hl).choose_spec.2.2 j.val j.property _ d.property
      (Nat.le_of_lt_succ d.val.isLt)).1 _ (fun i => Flat.Data.compact_valid _ (h.item hl j d i).property)
  exact e.buildAny valid h.large h.time (by omega) (lo j) (hi j h.large)
    (t:=ScanCost.cutoff q (n^5)) (parameters h.large hq)

theorem plain_ok (e : Flat.Entry n)
    (id : e = h.plainAt hl j (Flat.Book.select h.large q hq)) :
    fromPlain hl j h q hq e id = h.plainReader hl j q hq := by
  subst e
  rfl

def plain (deg : CoversSeeds L D) (guard : 2^(n*q) ≤ 8*N) :
    {z : Realized n q L (Grid.point n j.val) (catalogCost L (Flat.scaleCost L)) × ℕ //
      z.1 = h.plainReader hl j q hq ∧ z.2 ≤ Flat.Tilt.ledgerLimit L D N} :=
  let r := h.plainMeasured hl j q hq (deg n (Nat.lt_of_lt_of_le (by decide) h.large)) guard
  ⟨(fromPlain hl j h q hq r.val.1 r.property.1,r.val.2),
    plain_ok hl j h q hq _ r.property.1,r.property.2⟩

end Zero

section Wide
variable (h : Flat.Tilt.Paid n t L) (hp : 1 ≤ M) (hm : M^2 ≤ n)
    (q : ℕ) (hq : Φ n ≤ q)

def fromWide (e : Flat.Entry n)
    (id : let p := parameters h.large hq
          e = (h.entry hl j M hm _ p.shapes.1 p.shapes.2.1).val) :
    Tilting n q M L (Grid.point n j.val) (Flat.Tilt.cost L) := by
  let p := parameters h.large hq
  have valid : e.WideValid (depth n q) (Flat.scaleCost L) L M (Grid.point n j.val) := by
    rw [id]
    exact (h.entry hl j M hm _ p.shapes.1 p.shapes.2.1).property
  let F := e.fundedWide valid h.large hm p (fun i _ =>
    (e.cell i).2.wideSourceCode h.large hm hp p valid.fits (valid.data i))
  exact e.buildWide valid h.large hm hp (by omega) (lo j) (hi j h.large) p F
    (le_max_right ..) (le_max_left ..)

theorem wide_ok (e : Flat.Entry n)
    (id : let p := parameters h.large hq
          e = (h.entry hl j M hm _ p.shapes.1 p.shapes.2.1).val) :
    fromWide hl j h hp hm q hq e id = h.lookup hl j hp hm q hq := by
  subst e
  rfl

def wide (deg : CoversSeeds L D) (guard : 2^(n*q) ≤ 8*N) :
    {z : Tilting n q M L (Grid.point n j.val) (Flat.Tilt.cost L) × ℕ //
      z.1 = h.lookup hl j hp hm q hq ∧ z.2 ≤ Flat.Tilt.ledgerLimit L D N} :=
  let r := h.measured hl j M hm q hq (deg n (Nat.lt_of_lt_of_le (by decide) h.large)) guard
  ⟨(fromWide hl j h hp hm q hq r.val.1 r.property.1,r.val.2),
    wide_ok hl j h hp hm q hq _ r.property.1,r.property.2⟩

end Wide

end StationSeed
end ThinMatmul.Cascade.Compile.Guarded.First
