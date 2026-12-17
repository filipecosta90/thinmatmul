import MeshGuard
import MeshAssemble
import MeshOne
import MeshInitial

/-! A total integer decoder. Real feasibility facts certify the result,
but no real number is an input to the construction. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5600
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Splits.Mesh
open Scale (Itinerary)
variable {a b c n d : ℕ}

def rational (a b c : ℕ) (i : MultiState.Leg) : ℝ :=
  ((IntegerChoice.opposite a b c i : ℚ) / IntegerChoice.areaSum a b c : ℚ)

theorem rational_eq (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rational a b c = ThinMatmul.Shape.z a b c := by
  funext i
  have law := IntegerChoice.shape ha hb hc
  unfold rational
  push_cast
  rw [← law.number]
  exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr law.positive.ne')

def emit (a b c n d : ℕ) (h : Guard a b c n d) :
    Itinerary (makeSize a b c h.pos h.cb h.ba) 150001 300001 n d :=
  let hb := h.pos.trans_le h.cb
  let ha := hb.trans_le h.ba
  let ez := rational_eq ha hb h.pos
  assemble initial @one_run (C:=150001) (s:=makeSize a b c h.pos h.cb h.ba)
    (by decide) (Nat.cast_pos.mpr h.pos) h.tiny h.big h.many h.cap h.floor
    (rational a b c) ez (IntegerChoice.script a b c n)
    (by rw [ez];exact IntegerChoice.curved ha hb h.pos (by have := h.big;omega))
    (bank a b c n d) (fun m _ => bank_eq ha hb h.pos ez n d m)

structure Output (a b c n d : ℕ) where
  guard : Guard a b c n d
  path : Itinerary (makeSize a b c guard.pos guard.cb guard.ba) 150001 300001 n d

def decode (a b c n d : ℕ) : Option (Output a b c n d) :=
  if e : accept a b c n d then
    let h := accept_iff.mp e
    some ⟨h,emit a b c n d h⟩
  else none

theorem decode_ok (h : Guard a b c n d) :
    decode a b c n d = some ⟨h,emit a b c n d h⟩ := by
  rw [decode,dite_eq_left (accept_iff.mpr h)]

theorem decode_exact (u : Output a b c n d) :
    decode a b c n d = some u ↔ u.path = emit a b c n d u.guard := by
  cases u
  rw [decode_ok (by assumption)]
  simp [eq_comm]

theorem decode_none : decode a b c n d = none ↔ ¬Guard a b c n d := by
  by_cases h : Guard a b c n d
  · simp [decode_ok h,h]
  have nh : ¬ accept a b c n d := fun v => h (accept_iff.mp v)
  simp [decode,h,nh]

end ThinMatmul.Aspect.Splits.Mesh
