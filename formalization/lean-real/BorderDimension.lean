import BorderRaw
import BorderSchedule

/-! The two readers on X partition its physical dimension exactly.
Consequently the ordinary probability determines the exchanged one. -/
set_option autoImplicit false
set_option maxHeartbeats 930000
noncomputable section
namespace ThinMatmul.Border
variable {s : ℕ}

def extent (v : Box) (o : Fin 3) : ℕ :=
  if o = 0 then v 1 + v 2 - 1 else v 0

namespace Series
variable (S : Series s)

def span (w : List Bool) := extent (S.sizes w.length) (S.output w)

theorem span_pos (w : List Bool) (h : w.length ≤ s) : 0 < S.span w := by
  unfold span extent
  have a := S.pos _ h 1
  have b := S.pos _ h 2
  split
  · omega
  exact S.pos _ h 0

theorem span_skip (w : List Bool) (h : w.length < s) (a : S.target w.length = S.output w) :
    S.span (w++[false]) = S.span w := by
  have e (i : Fin 3) (ne : i ≠ S.output w) :
      S.sizes (w.length+1) i = S.sizes w.length i := by
    simpa [a,ne] using (S.drop _ h i).symm
  unfold span extent
  rw [List.length_append,S.next w h]
  change (if S.output w = 0 then S.sizes (w.length+1) 1 + S.sizes (w.length+1) 2 - 1
      else S.sizes (w.length+1) 0) = _
  by_cases z : S.output w = 0
  · rw [ite_eq_left z,ite_eq_left z,e 1 (by omega),e 2 (by omega)]
  rw [ite_eq_right z,ite_eq_right z,e _ (Ne.symm z)]

theorem dimension_sum (v : Box) (a : 0 < v 1) :
    v 0 + v 1 + v 2 = extent v 0 + v 0 + 1 := by
  simp only [extent,ite_true]
  omega

theorem partition_x (w : List Bool) (h : w.length < s)
    (active : S.target w.length ≠ S.output w) (read : S.leg w ≠ 0) :
    (S.p w.length+1)*S.span (w++[false]) + S.span (w++[true]) = S.p w.length*S.span w := by
  let d := w.length
  let j := S.target d
  let v := S.sizes d
  let u := S.sizes (d+1)
  let r := S.stride d
  let p := S.p d
  let o := S.output w
  have zero : j = 0 ∨ o = 0 := by
    by_contra! q
    exact read (by simp [leg,remaining,show S.target w.length ≠ 0 from q.1,show S.output w ≠ 0 from q.2])
  have keep (i) (ne : i ≠ j) : v i = u i := by simpa [show i ≠ S.target d from ne] using S.drop d h i
  have dec : v j = u j + r := by simpa [j,r] using S.drop d h j
  have div : (p+1)*r+1 = v 0+v 1+v 2 := S.div d h
  have p1 : 0 < v 1 := S.pos d h.le 1
  have q1 : 0 < u 1 := S.pos (d+1) h 1
  have all : v 0+v 1+v 2 = u 0+u 1+u 2 + r := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with e|e|e
    · rw [keep 1 (by omega),keep 2 (by omega),← e,dec];omega
    · rw [keep 0 (by omega),keep 2 (by omega),← e,dec];omega
    · rw [keep 0 (by omega),keep 1 (by omega),← e,dec];omega
  unfold span
  rw [S.next w h,S.next w h,List.length_append,List.length_append]
  change (p+1)*extent u o + extent u j = p*extent v o
  have uv := dimension_sum u q1
  have vv := dimension_sum v p1
  rw [Nat.add_mul,one_mul] at div
  rw [Nat.add_mul,one_mul]
  change j ≠ o at active
  rcases zero with j0|o0
  · rw [j0] at dec active ⊢
    have f (z : Box) : extent z o = z 0 := ite_eq_right active.symm
    rw [f,f,dec,Nat.mul_add]
    omega
  · rw [o0] at active ⊢
    have old := keep 0 active.symm
    have f : extent u j = u 0 := ite_eq_right active
    have e : extent v 0 = extent u 0 + r := by omega
    rw [f,e,Nat.mul_add]
    omega

def ordinary (w : List Bool) :=
  ((S.p w.length:ℝ)+1) * S.span (w++[false]) / ((S.p w.length:ℝ)*S.span w)

def Prescribed := ∀ w : List Bool, w.length < s → S.target w.length ≠ S.output w →
  S.leg w ≠ 0 → S.chance w = S.ordinary w

theorem ordinary_range (w : List Bool) (h : w.length < s)
    (active : S.target w.length ≠ S.output w) (read : S.leg w ≠ 0) :
    0 ≤ S.ordinary w ∧ S.ordinary w ≤ 1 := by
  have pos : 0 < S.p w.length := lt_of_lt_of_le (by decide) (S.width _ h)
  have large := S.span_pos _ h.le
  refine ⟨by unfold ordinary;positivity, (div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast le_trans (Nat.le_add_right _ _) (S.partition_x w h active read).le

def prescribe : Series s :=
  { S with
    chance := fun w => if w.length < s ∧ S.target w.length ≠ S.output w ∧ S.leg w ≠ 0 then
      S.ordinary w else S.chance w
    valid := fun w => by
      split
      · next t => exact S.ordinary_range _ t.1 t.2.1 t.2.2
      · exact S.valid w }

theorem prescribed : S.prescribe.Prescribed := by
  intro w h active read
  change (if w.length < s ∧ S.target w.length ≠ S.output w ∧ S.leg w ≠ 0 then
    S.ordinary w else S.chance w) = S.ordinary w
  rw [ite_eq_left ⟨h,active,read⟩]
end Series
end ThinMatmul.Border
