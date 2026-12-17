import LivePrefix

/-! Serialize the digit word in block order. Reindexings act inside
the current window only. A suffix therefore still has the same
address after changing any of the coordinates in this window. -/
namespace ThinMatmul.LiveChart
open BlockVariance (Tuple Move center blockMoves)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
abbrev Entry := Σ m : Move, m.Slot

def serial : (l : List Move) → Tuple l → List Entry
  | [],_ => []
  | m::l,x => ⟨m,x.1⟩ :: serial l x.2

theorem serial_size (l : List Move) (x : Tuple l) : (serial l x).length = l.length := by
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg Nat.succ (ih x.2)

theorem serial_inj (l : List Move) : Function.Injective (serial l) := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons m l ih =>
    intro x y h
    simp only [serial,List.cons.injEq,Sigma.mk.injEq,heq_eq_eq,true_and] at h
    exact Prod.ext h.1 (ih h.2)

theorem serial_append (l r : List Move) (x : Tuple l) (y : Tuple r) :
    serial (l++r) (combine l r (x,y)) = serial l x ++ serial r y := by
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg (List.cons (⟨m,x.1⟩ : Entry)) (ih x.2)

structure Order (l r : List Move) where
  e : Tuple l ≃ Tuple r
  law : ∀ x, center ℝ r (e x) = center ℝ l x
  list : ∀ x, serial r (e x) = serial l x

def castOrder {l r : List Move} (h : l = r) : Order l r := by
  subst r
  exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl⟩

structure Insert (l a b c r : List Move) where
  pair : Tuple l × Tuple b ≃ Tuple r
  out : Tuple l ≃ Tuple a × Tuple c
  score : ∀ x y, center ℝ r (pair (x,y)) = center ℝ l x + center ℝ b y
  law : ∀ x y, serial r (pair (x,y)) =
    serial a (out x).1 ++ serial b y ++ serial c (out x).2

def insert {l a b c r : List Move} (h : l = a ++ c) (j : r = a ++ b ++ c) :
    Insert l a b c r := by
  subst l r
  let out := (combine a c).symm
  let e : Tuple (a++c) × Tuple b ≃ Tuple a × Tuple c × Tuple b :=
    (out.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let g : Tuple a × Tuple c × Tuple b ≃ Tuple (a++b) × Tuple c :=
    (((Equiv.refl (Tuple a)).prodCongr (Equiv.prodComm _ _)).trans
      (Equiv.prodAssoc _ _ _).symm).trans ((combine a b).prodCongr (Equiv.refl _))
  refine ⟨(e.trans g).trans (combine _ _),out,?_,?_⟩
  · intro x y
    change center ℝ _ (combine (a++b) c (combine a b ((out x).1,y),(out x).2)) = _
    rw [add,add,add_right_comm,← add a c,Prod.mk.eta]
    simp [out]
  · intro x y
    change serial _ (combine (a++b) c (combine a b ((out x).1,y),(out x).2)) = _
    rw [serial_append,serial_append]

end
end ThinMatmul.LiveChart
