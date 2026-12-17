import ThinMatmul.PackedHistoryBinary
import ThinMatmul.PackedHistoryWidth

/-!
Appendix E, packing and separating histories. For each integer the held
leg provides x, the two reader indices satisfy z=x+y, and the z-reader
subtracts its own packed integer. On a surviving triple this returns y.
-/
namespace ThinMatmul.PackedHistory
open PackedDigit (value)

variable {B : Nat} {l : List Batch} {R : Type} [DecidableEq R]

def crop (B : Nat) (x : Triple (History l)) (Z : Integers) : Integers :=
  fun a i => Z a i - value B (stream B (x (a+2)) a i)

theorem returned (B : Nat) (Y : Integers) (x : Triple (History l)) (h : Aligned x) :
    crop B x (outputs (inputs B empty x) Y) = Y := by
  funext a i
  simp only [crop, outputs, inputs, numbers, empty, List.nil_append, h (a+2) a]
  omega

theorem convolution_range (hb : 4 ≤ B) (Y L : Integers) (x : Triple (History l))
    (hy : ∀ a i, 0 ≤ Y a i ∧ Y a i < L a i) (a : Fin 3) (i : Nat) :
    let X := inputs B empty x
    let Z := outputs X Y
    let size := (B:Int)^lengths B l a i
    0 ≤ X a i ∧ X a i < size ∧ 0 ≤ Z a i ∧ Z a i < size + L a i - 1 := by
  have hx := stream_bounds hb (x a) a i
  have h := hy a i
  simp only [outputs, inputs, numbers, empty, List.nil_append]
  omega

/-- Arbitrary adaptive batches. There are exactly the advertised
number of legal histories. Under the digit and convolution tests the
triangular blocks survive once on each diagonal and never elsewhere.
The returned index belongs to the reader interval and equals y. -/
theorem packed_histories (hb : 4 ≤ B) (small : ∀ b ∈ l, b.s ≤ B) (P : Policy R l)
    (Y L : Integers) (hy : ∀ a i, 0 ≤ Y a i ∧ Y a i < L a i) :
    let choices := (all l).map (execute P)
    choices.Nodup ∧ choices.length = (l.map Batch.M).prod ∧
    (∀ u, u ∈ choices ↔ Legal P u) ∧
    ∀ x : Triple (History l),
      let C := copies B P empty Y x
      let Z := outputs (inputs B empty x) Y
      (Aligned x → C = 1 ∧ crop B x Z = Y ∧
        ∀ a i, 0 ≤ crop B x Z a i ∧ crop B x Z a i < L a i) ∧
      (¬Aligned x → C = 0) := by
  obtain ⟨nd,len,legal⟩ := count P
  refine ⟨nd,len,legal,fun x => ?_⟩
  have room : fits B l := fun b h => Nat.le_trans (width_spec hb b).1 (small b h)
  obtain ⟨yes,no⟩ := separation hb room P Y x
  exact ⟨fun e => ⟨yes e, returned B Y x e, by rw [returned B Y x e]; exact hy⟩, no⟩

end ThinMatmul.PackedHistory
