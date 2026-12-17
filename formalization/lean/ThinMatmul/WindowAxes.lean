import ThinMatmul.WindowIndices

/-!
# Tensor products indexed by root occurrences

Each occurrence has its own local map. The product on an empty
list is the identity on a singleton coordinate. These identities
are equalities on arbitrary arrays.
-/
namespace ThinMatmul.BlockVariance.Reader
open Lean.Grind WindowShear SpareCopies
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)} {a : Reader K N}

abbrev Maps (l : List (Reader K N)) :=
  {a : Reader K N} → Cursor a l → Op K (Local a)

namespace Maps

def tail (f : Maps (a::l)) : Maps l := fun i => f (.later a i)
def one (l : List (Reader K N)) : Maps l := fun _ => id
def after (f g : Maps l) : Maps l := fun i => f i ∘ g i

def tensor : (l : List (Reader K N)) → Maps l → Op K (Space l)
  | [],_ => id
  | a::l,f => kron (f (.here (a := a))) (tensor l (tail f))

def IsLinear (f : Maps l) := ∀ {a : Reader K N} (i : Cursor a l), Linear (f i)

theorem tensor_linear (f : Maps l) (hf : IsLinear f) : Linear (tensor l f) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons a l ih =>
    exact kron_linear (hf .here) (ih (tail f) (fun j => hf (.later a j)))

theorem unit (l : List (Reader K N)) : tensor l (one l) = id := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change kron (id : Op K (Local a)) (tensor l (one l)) = _
    rw [ih]; rfl

theorem compose (f g : Maps l) (hf : IsLinear f) (hg : IsLinear g) :
    tensor l f ∘ tensor l g = tensor l (after f g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hf' : IsLinear (tail f) := fun i => hf (.later a i)
    have hg' : IsLinear (tail g) := fun i => hg (.later a i)
    change kron (f .here) (tensor l (tail f)) ∘ kron (g .here) (tensor l (tail g)) = _
    rw [kron_comp (hg .here) (tensor_linear _ hf') a.root.schedule,ih _ _ hf' hg']
    rfl

def line : {l : List (Reader K N)} → Cursor a l → Op K (Local a) → Maps l
  | _,.here,F,_,.here => F
  | _,.here,_,_,.later _ _ => id
  | _,.later _ _,_,_,.here => id
  | _,.later _ i,F,_,.later _ j => line i F j

theorem single (i : Cursor a l) (F : Op K (Local a)) (v : Vec K (Space l)) (z : Space l) :
    tensor l (line i F) v z = F (v ∘ i.put z) (i.read z) := by
  induction i with
  | @here l =>
    change kron F (tensor l (one l)) v z = _
    rw [unit]; rfl
  | @later l b i ih =>
    exact ih (fun x => v (z.1,x)) z.2

@[simp] theorem same (i : Cursor a l) (F : Op K (Local a)) : line i F i = F := by
  induction i with
  | here => rfl
  | later _ _ ih => exact ih

theorem elsewhere {b : Reader K N} (i : Cursor a l) (F : Op K (Local a)) (j : Cursor b l)
    (h : i.index ≠ j.index) : line i F j = id := by
  induction i with
  | here => cases j with
    | here => exact (h rfl).elim
    | later => rfl
  | later c i ih => cases j with
    | here => rfl
    | later _ j => exact ih j (fun he => h (congrArg Nat.succ he))

theorem linear_line (i : Cursor a l) (F : Op K (Local a)) (hf : Linear F) :
    IsLinear (line i F) := by
  intro b j
  change Linear (line i F j)
  by_cases e : i.index = j.index
  · obtain ⟨rfl,rfl⟩ := i.equal j e
    rw [same]; exact hf
  · rw [elsewhere _ _ _ e]; exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end Maps
end ThinMatmul.BlockVariance.Reader
