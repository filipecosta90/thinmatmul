import TiltDirectPage

/-! Pull the ordered scale list through links, reversible networks,
parallel calls and renaming. Register arithmetic does not alter it. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
variable {K A B I O J R T : Type}

def coeff : Gate K R → Option K
  | .scale c _ => some c
  | _ => none

def scalars (l : List (Gate K R)) := l.filterMap coeff

theorem scalar_count (l : List (Gate K R)) : (scalars l).length ≤ l.length :=
  List.length_filterMap_le ..

def copies (n : ℕ) (l : List A) := (List.replicate n l).flatten

@[simp] theorem copies_zero (l : List A) : copies 0 l = [] := rfl

@[simp] theorem copies_succ (n : ℕ) (l : List A) :
    copies (n+1) l = l ++ copies n l := by simp [copies,List.replicate_succ]

@[simp] theorem count_copies (n : ℕ) (l : List A) : (copies n l).length = n*l.length := by
  simp only [copies,List.length_flatten,List.map_replicate,List.sum_replicate_nat]

theorem copies_map (f : A → B) (n : ℕ) (l : List A) :
    (copies n l).map f = copies n (l.map f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,List.map_append,ih,copies_succ]

theorem tagged (r : A) (l : List (Gate K R)) :
    scalars (l.map (GroupedRect.tagged r)) = scalars l := by
  have e : coeff ∘ (GroupedRect.tagged (K:=K) (R:=R) r) = coeff := by
    funext g;cases g <;> rfl
  rw [scalars,List.filterMap_map,e]
  rfl

theorem moved (f : R → T) (l : List (Gate K R)) :
    scalars (l.map (Link.move f)) = scalars l := by
  have e : coeff ∘ (Link.move (K:=K) f) = coeff := by
    funext g;cases g <;> rfl
  rw [scalars,List.filterMap_map,e]
  rfl

theorem cat (u v : List (Gate K R)) : scalars (u ++ v) = scalars u ++ scalars v :=
  List.filterMap_append

theorem bridge (f : J → R) (g : J → T) (l : List J) :
    scalars (K:=K) (l.map (Link.bridge f g)) = [] := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

theorem link (P : Network K I J) (Q : Network K J O) :
    scalars (Link.link P Q).gates = scalars P.gates ++ scalars Q.gates := by
  simp only [Link.link,cat,moved,bridge,List.append_nil]

theorem graft (P : Network K I J) (Q : Network K A O) (f : A → J) :
    scalars (Bank.graft P Q f).gates = scalars P.gates ++ scalars Q.gates :=
  link (Bank.ports P Q.inputs Q.inDistinct f) Q

theorem repeat_rows (l : List A) (g : List (Gate K R)) :
    scalars (repeatGates l g) = copies l.length (scalars g) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [repeatGates,List.flatMap_cons,cat,tagged,List.length_cons,copies_succ]
    exact congrArg (fun z => scalars g ++ z) ih

theorem adjoint (P : Network K I J) :
    scalars P.transpose.gates = (scalars P.gates).reverse := by
  have e : coeff ∘ (@Gate.transpose K P.Reg) = coeff := by funext g;cases g <;> rfl
  simp only [Network.transpose,scalars,List.filterMap_map,e,List.filterMap_reverse]

end ThinMatmul.BudgetTransfer.Flat.Direct
