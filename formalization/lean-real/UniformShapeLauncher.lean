import UniformShapeAll
/-! First-order launcher. Only natural dimensions, digit descriptions,
the width and the amplification power are read to select the tape
and image. None of the real inputs to the estimates are consulted. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 5300
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Mesh.Transition
open WordRAM Straight
variable {a b c C h W k t d e f : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def oneChip (valid : Valid l) (W h C : ℕ) : Option (Image (2*C)) :=
  if hh : 0<h then
    if hc : 0<C then
      if hw : capacity h C ≤ W then
        if hf : lengthBits 1 (layout l 1) ≤ 2*C*h then
          some (image (room_of_capacity (W:=W) hh (by omega : 0<2*C)
            (by rw [← mul_assoc];exact hw)) hf (layout_valid _ _ valid))
        else none
      else none
    else none
  else none

def launch (valid : Valid l) (W h C d e f t : ℕ) : Option (Kit C) := do
  let a := root d t
  let b := root e t
  let c := root f t
  let F ← Tape.read (Mesh.build a b c).tape
  let v ← oneChip valid W h C
  return ⟨a,b,c,F,v⟩

def operate (valid : Valid l) (W h C d e f t : ℕ) (law X Y : List ℕ) :=
  (launch valid W h C d e f t).map fun s =>
    s.body.amplify s.hardware.chip W h 1 l.length (lengthBits 0 l) s.a s.b s.c t d e f law X Y

def integers (W h C H d e f t : ℕ) (X Y : List ℤ) :=
  (launch (Monic.data_valid (Signed.legal h e H)) W h C d e f t).map fun s =>
    Signed.solve s.body s.hardware.chip W h H s.a s.b s.c t d e f X Y

theorem oneChip_ok (valid : Valid l) (hh : 0<h) (hs : 0<lengthBits 0 l)
    (fit : lengthBits 0 l ≤ C*h) (room : capacity h C ≤ W) :
    ∃ v, oneChip valid W h C = some v ∧ v.chip.Small h ∧
      v.chip.Correct W h (layout l 1) := by
  have hc := Nat.pos_of_mul_pos_right (hs.trans_le fit)
  have ok : lengthBits 1 (layout l 1) ≤ 2*C*h := by
    refine (len_bound _).2.trans ?_
    rw [bits_layout,one_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ fit
  rw [oneChip,dite_eq_left hh,dite_eq_left hc,dite_eq_left room,dite_eq_left ok]
  exact ⟨_,rfl,image_ok ..⟩

theorem launch_ok (valid : Valid l) (hh : 0<h) (hs : 0<lengthBits 0 l)
    (fit : lengthBits 0 l ≤ C*h) (room : capacity h C ≤ W) (d e f t : ℕ) :
    let a := root d t
    let b := root e t
    let c := root f t
    let Q := Mesh.build a b c
    ∃ v : Image (2*C), launch valid W h C d e f t = some ⟨a,b,c,Q.emit,v⟩ ∧
      v.chip.Small h ∧ v.chip.Correct W h (layout l 1) := by
  intro a b c Q
  obtain ⟨v,hit,small,valid⟩ := oneChip_ok valid hh hs fit room
  refine ⟨v,?_,small,valid⟩
  simp only [launch,Named.tape,Tape.exact_read,hit]
  rfl

end ThinMatmul.Aspect.Mesh.Transition
