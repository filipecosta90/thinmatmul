import UniformShapeReceipt
import FieldIntegral
/-! The field implementation reads the roots, the generated tape
and the exact image returned by the local hardware compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Field
open Real Filter WordRAM Straight
open PackedRam (width blocks lanes blocks_min)
variable {d e f a b c t k h C n p r L w D : ℕ}
variable {x R U V Y z i j l M u : ℝ}
variable {P : ParserCharge} {T : Mesh.Tariff}

open PackedRam (matrix)
variable {hp : 2≤p}

theorem compare (hc : 0<C) :
    Transition.envelope C k ≤ reserve C k := by
  unfold Transition.envelope Transition.fullRate Transition.intRate Transition.rate
    reserve full factor
  have h : 1 ≤ C*C+C*C*C :=
    (Nat.mul_pos hc hc).trans_le (Nat.le_add_right ..)
  omega

theorem Run.assembled (run : Run P T C h w d e f hp r z) :
    Transition.Proof P T C h (2^(w*h)) d e f z := by
  obtain ⟨roots,limit,_,s⟩ := run
  have nz := (Nat.cast_nonneg _).trans s.df
  have hc : 0<C := Nat.pos_of_mul_pos_right
    ((Nat.mul_pos s.width (by unfold PackedRam.width;omega : 0<PackedRam.width p)).trans_le s.len)
  refine ⟨s.left,s.middle,s.right,s.df,s.hh,s.budget,s.room,?_,s.cost⟩
  exact Transition.cover roots s.df
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (compare hc)) le_rfl) nz) limit)

def Program (P : ParserCharge) (T : Mesh.Tariff) (C h w d e f : ℕ)
    (hp : 2≤p) (r : ℕ) (z : ℝ) :=
  let t := power P T+3
  let W : ℕ := 2^(w*h)
  let a := root d t
  let b := root e t
  let c := root f t
  let Q := Mesh.build a b c
  let l := Monic.digits hp r
  let valid := Monic.digits_valid hp r
  (∃ v : Image (2*C), Transition.launch valid W h C d e f t = some ⟨a,b,c,Q.emit,v⟩ ∧
    v.chip.Small h ∧
    let L := rootTime d e f t +
      (Transition.ticket P T Q + Q.emit.elapsed v.chip h 1 l.length a b c t + Monic.prepare r)
    L + 1024*(d*f) < W ∧ (L:ℝ) ≤ full C (power P T)*z) ∧
  ∀ (poly : List ℕ) (X : Grid d e → Monic.V p r) (Y : Grid e f → Monic.V p r),
    Transition.operate valid W h C d e f t (Monic.table p r poly) (binary l 1 X) (binary l 1 Y) =
      some (binary l 1 (matrix (bi (Monic.arithmetic hp r poly).op) X Y))

theorem Run.program (run : Run P T C h w d e f hp r z) :
    Program P T C h w d e f hp r z := by
  let k := power P T
  let t := k+3
  let l := Monic.digits hp r
  let Q := Mesh.build (root d t) (root e t) (root f t)
  have prog := run.assembled
  obtain ⟨_,room,_,s⟩ := id run
  have pos : 0 < lengthBits 0 l := by
    rw [Monic.digits_bits]
    exact Nat.mul_pos s.width (by unfold PackedRam.width;omega)
  have bits := (Monic.digits_bits hp r).le.trans s.len
  obtain ⟨v,hit,fast,time,ok⟩ := prog.started (Monic.digits_valid hp r) pos bits
  let L := Transition.ticket P T Q + Q.emit.elapsed v.chip h 1 l.length
    (root d t) (root e t) (root f t) t
  have work : ((L+Monic.prepare r:ℕ):ℝ) ≤ factor C k*z := by
    rw [factor,Nat.cast_add L,Nat.cast_add (wideRate _ _ _),add_mul]
    exact add_le_add time (prepare s.hh s.budget s.len s.df)
  have price : ((rootTime d e f t+(L+Monic.prepare r):ℕ):ℝ) ≤ full C k*z := by
    rw [Nat.cast_add]
    exact (add_le_add le_rfl work).trans (run.price ((Nat.cast_nonneg _).trans s.df)).1
  refine ⟨⟨v,hit,fast,?_,price⟩,?_⟩
  · refine Transition.addresses price s.df ?_
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (Nat.le_add_right ..)) le_rfl)
      ((Nat.cast_nonneg _).trans s.df)) room
  · intro poly X Y
    dsimp only [Transition.operate]
    rw [hit,Option.map_some]
    exact congrArg some (ok (Monic.arithmetic hp r poly) X Y)

end ThinMatmul.Aspect.Mesh.Field
