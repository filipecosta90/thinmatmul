import SeedWord
set_option autoImplicit false
namespace ThinMatmul.LiveChart
open ReaderResidue BlockVariance

def digitEq : (l : List Move) → DecidableEq (Tuple l)
  | [] => inferInstanceAs (DecidableEq Unit)
  | a :: l => letI : DecidableEq (Tuple l) := digitEq l
              inferInstanceAs (DecidableEq (a.Slot × Tuple l))

def findLabel {A B : Type} [DecidableEq B] (a : Schedule A) (b : Schedule B)
    (nd : b.entries.Nodup) (f : A → B) (ord : a.entries.map f = b.entries) : A ≃ B := by
  have ref : Function.Bijective f := (byOrder a b nd f ord).bijective
  have hit (y : B) : (a.entries.find? (fun x => decide (f x = y))).isSome := by
    apply List.find?_isSome.mpr
    obtain ⟨x,h⟩ := ref.2 y
    exact ⟨x,a.covers _,decide_eq_true h⟩
  let back : B → A := fun y => (a.entries.find? (fun x => decide (f x = y))).get (hit y)
  have right (y : B) : f (back y) = y := by
    apply of_decide_eq_true
    exact List.find?_some (p:=fun x => decide (f x = y)) (Option.some_get (hit y)).symm
  exact ⟨f,back,fun x => ref.1 (right _),right⟩

def toTuple {n m : ℕ} (D : Digits n m) : D.Labels ≃ Tuple D.moves :=
  letI := digitEq D.moves
  findLabel D.schedule _ (tuples_nd _) D.toTuple D.tuple_order

theorem labels_eq : @labels = @toTuple := by
  funext n m D
  exact Equiv.ext (fun _ => rfl)
end ThinMatmul.LiveChart
