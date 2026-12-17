import CatalogLevels
import StraightCatalog

/-! Remove the aspect and cost labels before running the search.
The resulting function takes only the two sizes and a list of
integer records. -/
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n d L C q a b K W R : ℕ} {δ A ρ σ : ℝ}

abbrev Runtime (d : ℕ) := (a b : ℕ) → List Entry → Option (Output a b d)

def empty : Runtime 0 := fun a b _ => some (.zero a b)

def extend (g : Reader n L σ A) (t : Runtime d) : Runtime (d+1) :=
  fun a b xs => match xs with
  | [] => none
  | (q,u,v,h,w)::rest =>
    if large : Φ n ≤ q then
      let r := g q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.F.x*u ∧ b ≤ w*r.F.y*v then
        (t h w rest).map (fun p => p.append r a b u v good)
      else none
    else none

theorem extend_eq (g : Reader n L σ A) (hn : 0 < n) (sl : 0 ≤ σ) (su : σ ≤ 1)
    (t : Book L ρ (A + 2) d)
    (near : |σ-ρ| ≤ 1/n) (hl : 0 ≤ ρ) (hu : ρ ≤ 1) :
    extend g t.run = (Book.more n (fun q h => Grid.shift (g q h)
      hn near hl hu sl su) t).run := by
  funext a b xs
  cases xs with
  | nil => rw [Book.run];rfl
  | cons e l =>
    rcases e with ⟨q,u,v,h,w⟩
    rw [Book.run]
    rfl

def search (t : Runtime d) (a b K W R : ℕ) :
    List (List Entry) → Option (Answer a b d K W R)
  | [] => none
  | x::xs =>
    match (t a b x).bind (check K W R) with
    | some p => some p
    | none => search t a b K W R xs

theorem search_eq (t : Book L ρ A d) (a b K W R : ℕ) (xs : List (List Entry)) :
    search t.run a b K W R xs = t.search a b K W R xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [search,Book.search,ih]
    cases (t.run a b x).bind (check K W R) <;> rfl

end ThinMatmul.Cascade.Compile
