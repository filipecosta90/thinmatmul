import LiveResult
set_option autoImplicit false
namespace ThinMatmul.LiveChart
open BlockVariance

def pairTuple : (l r : List Move) → Tuple l × Tuple r ≃ Tuple (l++r)
  | [], _ => ⟨fun x => x.2,fun y => ((),y),fun _ => rfl,fun _ => rfl⟩
  | a :: l,r => (Equiv.prodAssoc a.Slot (Tuple l) (Tuple r)).trans
    ((Equiv.refl _).prodCongr (pairTuple l r))

theorem combine_eq : combine = pairTuple := by
  funext l r
  apply Equiv.ext
  induction l with
  | nil => intro x; rfl
  | cons a l ih => intro x; exact congrArg (fun z => (x.1.1,z)) (ih (x.1.2,x.2))

attribute [local csimp] combine_eq
def insertNow {l a b c r : List Move} (h : l = a ++ c) (j : r = a ++ b ++ c) :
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

theorem insert_eq : @insert = @insertNow := rfl
end ThinMatmul.LiveChart
