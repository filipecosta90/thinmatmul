import ChainStageLoad
import ChainInsert

/-! At the group exit the available copies support all convolution
slots and tags as parallel prefixes. Nested prefixes fit in the same
array by the injection proved for each pooled block. -/
namespace ThinMatmul.ChainRows.Prefix
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (Fixed Selected On fixed_of_numbers)
open PackedHistory (History Batch all numbers empty)
open PackedRestriction (Slot Dimensions Tag Wire Dot Row insertRow tags)
open PackedReserve (Within)
open PackedBranch (unpack)
open IntegralLayers (raw)
open Panel (total)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open MultiState (Coord schedule schedule_nd)
open BodyColumns (Grid)
open scoped Classical
noncomputable section
variable {m n D C P B b c d u N I U V t base : ℕ} {hm : 0 < m} {l : List Batch}
  {A M L R : Dimensions} {cap : Within d M R} {s₀ : Slot → Wire M d → K hm}
  {S X Y Z : Type} {xs : List X} {ys : List Y} {zs : List Z}
  {s : Schedule S} {w : Limit}

abbrev Lane (u base : ℕ) (l : List Batch) (R : Dimensions) (d : ℕ) :=
  Fin u × On (tags base l) × Wire R d

def rearrange (dst : BlockAddr (N*u) xs (tags base l) R d ↪ S) :
    Cells N (Lane u base l R d) xs ↪ S where
  toFun z := dst (finProdFinEquiv (z.1,z.2.1.1),z.2.2,z.2.1.2)
  inj' := by
    rintro ⟨i,⟨a,j⟩,x⟩ ⟨i',⟨a',j'⟩,x'⟩ e
    obtain ⟨e,k⟩ := Prod.mk.inj (dst.injective e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    rfl

variable (grid : Grid hm c b d A L M R cap 0 s₀)
    (take : Z → History l × Y × Dot)
    (mem : ∀ z ∈ zs, (take z).2.1 ∈ ys)
    (eq : ∀ j : Tag l × Slot, ∀ x y,
      (insertRow base 0 (take x).1 (take x).2.2 j : K hm) ≠ 0 →
      (insertRow base 0 (take y).1 (take y).2.2 j : K hm) ≠ 0 →
      numbers base empty (take x).1 0 = numbers base empty (take y).1 0 ∧
        ((take x).1 = (take y).1 → (take x).2.1 = (take y).2.1 → x = y))

def mask (mem : ∀ z ∈ zs, (take z).2.1 ∈ ys)
    (eq : ∀ j : Tag l × Slot, ∀ x y,
      (insertRow base 0 (take x).1 (take x).2.2 j : K hm) ≠ 0 →
      (insertRow base 0 (take y).1 (take y).2.2 j : K hm) ≠ 0 →
      numbers base empty (take x).1 0 = numbers base empty (take y).1 0 ∧
        ((take x).1 = (take y).1 → (take x).2.1 = (take y).2.1 → x = y))
    (hb : 4 ≤ base) (j : Tag l) (z : Wire R d) : Mask hm l ys zs where
  hist x := (take x).1
  addr x := (take x).2.1
  mark x := grid.load (fun i => insertRow base 0 (take x).1 (take x).2.2 (j,i)) z
  valid := mem
  bit := by
    intro x
    unfold BodyColumns.Grid.load
    split
    · exact insert_bit ..
    · exact .inl rfl
  same := by
    intro x y hx hy
    unfold BodyColumns.Grid.load at hx hy
    split at hx
    · rename_i h
      rw [dite_eq_left h] at hy
      obtain ⟨first,last⟩ := eq _ _ _ hx hy
      exact ⟨fixed_of_numbers hb _ _ first,last⟩
    · contradiction

include mem eq in
set_option maxHeartbeats 900000 in
theorem Parallel.masked {F : History l → Y → X → K hm}
    (hf : Parallel n D C P B s w xs ys F) (nd : ys.Nodup) (nz : zs.Nodup) (hb : 4 ≤ base)
    (room : BlockAddr (padded n D*u) xs (tags base l) R d ↪ S)
    (dst : BlockAddr (reserved n D*u) xs (tags base l) R d ↪ S)
    (q : Ports (reserved n D*u) zs S) :
    Stages n D C P B s true (w+wiring) dst q grid (fun x j =>
      Body.staged base 0 j zs take (fun h y => F h y x)) := by
  let acts := fun t : Lane u base l R d => mask grid take mem eq hb t.2.1.val t.2.2
  let ports := fun z : Cells (reserved n D) (Lane u base l R d) zs =>
      q (finProdFinEquiv (z.1,z.2.1.1),z.2.2)
  obtain ⟨code,ok⟩ := hf.load nd nz (rearrange room) (rearrange dst) ports acts
  refine ⟨code,?_⟩
  intro v data hv i x j z
  obtain ⟨⟨k,h⟩,rfl⟩ := finProdFinEquiv.surjective i
  have e := ok v (fun i a => data (finProdFinEquiv (i,a.1)))
    (fun i a y => hv _ _ y.property) k (h,j,z) x
  refine e.trans ?_
  unfold acts mask BodyColumns.Grid.load
  split
  · rfl
  · simp only [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,Panel.total_zero]

theorem Parallel.stages {f : Fin t → ℕ} {F : History l → Coord I U V t → X → K hm}
    (hf : Parallel n D C P B s w xs (schedule I U V f) F) (hb : 4 ≤ base)
    (left right : List Row) (hl : left.Nodup) (hr : right.Nodup)
    (room : BlockAddr (padded n D*u) xs (tags base l) R d ↪ S)
    (dst : BlockAddr (reserved n D*u) xs (tags base l) R d ↪ S)
    (q : Ports (reserved n D*u)
      (schedule (I*(all l).length) (U*left.length) (V*right.length) f) S) :
    Stages n D C P B s true (w+wiring) dst q grid (fun x j =>
      Body.staged base 0 j (schedule (I*(all l).length) (U*left.length) (V*right.length) f)
        (unpack l left right) (fun h y => F h y x)) :=
  hf.masked grid (unpack l left right) (take_mem l left right f)
    (insert_eq l left right hl hr base 0) (schedule_nd ..) (schedule_nd ..) hb room dst q

end
end ThinMatmul.ChainRows.Prefix
