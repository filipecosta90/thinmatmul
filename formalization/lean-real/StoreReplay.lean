import StoreReader

/-! Runtime input consists only of bits. The invariant certifies
decoding, and is erased before execution. The replay agrees even
when a trial fails or a requested budget is too small. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5000
namespace ThinMatmul.WordRAM.Literal
open BudgetTransfer.Flat.Stored

def Verified (xs : List Bool) : Prop :=
  ∀ p, readImage xs = some p → Valid p

def encode (s : Graded) := save (picture s)

theorem certified (s : Graded) : Verified (encode s) := by
  intro p e
  rw [encode,restore] at e
  cases Option.some.inj e
  exact valid s

def useImage (p : BudgetTransfer.Flat.Stored.Image) (h : Valid p) : Plans :=
  fun a b c _ =>
    ((pages p h (a*c)).run a c b (p.rate*(a*c)) (p.rate*(a*c))).map fun t =>
      Offer.middle (⟨_,t.val.plan,t.property.1⟩ : Offer a b c)

def load (xs : List Bool) (ok : Verified xs) : Plans :=
  match e : readImage xs with
  | none => fun _ _ _ _ => none
  | some p => useImage p (ok p e)

theorem loaded (s : Graded) : load (encode s) (certified s) = s.plans := by
  unfold load
  split
  · rename_i e
    rw [encode,restore] at e
    contradiction
  · rename_i p e
    have ep : picture s = p := Option.some.inj ((restore (picture s)).symm.trans e)
    subst p
    funext a b c limit
    simp only [useImage,recover,Graded.plans,Graded.generate_eq,Graded.offer,Option.map_map]
    rfl

end ThinMatmul.WordRAM.Literal

