import WindowReading
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 880000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedRestriction (Slot Dot Tag place returning insertRow Dimensions)
open PackedHistory (Batch History empty)
open BodyColumns (Grid)

variable {m C b t base : ℕ} {hm : 0 < m} {l : List Batch}
    {P L R : Dimensions} {cap : PackedReserve.Within t P R}
    {a : Fin 3} {f : Slot → PackedRestriction.Wire P t → K hm}

def signal (x : K hm) : Bool :=
  let D := (tower m).D
  decide (D.coord D.index (integral hm x) = 1)

theorem signal_ok {x : K hm} (h : x=0 ∨ x=1) : signal x = true ↔ x ≠ 0 := by
  have zz : signal (0 : K hm) = false := by
    simp only [signal]
    rw [← (extension hm).h.zero,integral_embed,← (tower m).D.embed_zero,(tower m).D.retract]
    rfl
  have oo : signal (1 : K hm) = true := by
    simp only [signal]
    rw [← (extension hm).h.one,integral_embed,← (tower m).D.embed_one,(tower m).D.retract]
    rfl
  rcases h with rfl|rfl
  · simp [zz]
  · rw [oo]
    exact iff_of_true rfl (fun e => by rw [e,zz] at oo;contradiction)

def detect [DecidableEq (PackedRestriction.Wire R t)] (hm : 0 < m) (base : ℕ) (a : Fin 3)
    (point : Slot → PackedRestriction.Wire R t) (h : History l) (q : Dot)
    (j : Tag l) (z : PackedRestriction.Wire R t) : Bool :=
  let u := place base h a q
  if point u = z then signal (@PackedRestriction.mark (K hm) (wired hm) base a u l empty h j) else false

theorem detect_ok [DecidableEq (PackedRestriction.Wire R t)]
    (grid : Grid hm C b t (PackedRestriction.sizes base l) L P R cap a f)
    (point : Slot → PackedRestriction.Wire R t) (at_grid : ∀ u, point u = grid.place u)
    (hb : 4 ≤ base) (enough : PackedRestriction.Wide base l t)
    (h : History l) (q : Dot) (ok : q ∈ returning t L a)
    (j : Tag l) (z : PackedRestriction.Wire R t) :
    detect hm base a point h q j z = true ↔
      grid.load (fun v => insertRow base a h q (j,v)) z ≠ 0 := by
  classical
  let d := place base h a q
  have mem := PackedRestriction.place_mem hb enough h a q ok
  unfold detect BodyColumns.Grid.load
  dsimp only
  rw [at_grid]
  by_cases e : grid.place d = z
  · have hit : ∃ x ∈ PackedRestriction.positions t (PackedRestriction.sizes base l) L a,
        grid.place x = z := ⟨_,mem,e⟩
    have eq := grid.distinct _ hit.choose_spec.1 _ mem (hit.choose_spec.2.trans e.symm)
    rw [ite_eq_left e,dite_eq_left hit,eq]
    unfold insertRow
    rw [show (MultiTensor.delta d d : K hm) = 1 by simp [MultiTensor.delta],Lean.Grind.Semiring.mul_one]
    exact signal_ok (PackedLink.mark_bit ..)
  · rw [ite_eq_right e]
    split
    next good =>
      have ne : d ≠ good.choose := fun c => e ((congrArg _ c).trans good.choose_spec.2)
      have off : (insertRow base a h q (j,good.choose) : K hm) = 0 :=
        by simp [insertRow,MultiTensor.delta,show place base h a q ≠ good.choose from ne,
          Lean.Grind.Semiring.mul_zero]
      rw [off]
      simp
    next => simp

end ThinMatmul.IntegralAlgebra.Recover
