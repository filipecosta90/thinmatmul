import MeshTable

/-! Generation traffic measured in bounded-integer primitives. At most
nine fields per price, one direction code, and a constant number of
linked-list cells are touched by each record operation. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.Aspect.Splits.Mesh
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair)
open Population (r ell)
variable {n d : ℕ} {w : Choice} {z : Leg → ℝ} {q : Pair}


namespace Generate

def digits (k : ℕ) : (t : ℕ) → t≤k → List (Fin k) → List (Fin k) × ℕ
  | 0,_,acc => (acc,1)
  | t+1,h,acc =>
    let a := digits k t (Nat.le_of_succ_le h) (⟨t,h⟩::acc)
    (a.1,a.2 + 8)

def series (k : ℕ) := digits k k le_rfl []

theorem digits_eq (k t : ℕ) (h : t≤k) (acc : List (Fin k)) :
    digits k t h acc =
      ((List.finRange t).map (Fin.castLE h) ++ acc,1+8*t) := by
  induction t generalizing acc with
  | zero => simp [digits]
  | succ t ih =>
    rw [digits, ih, List.finRange_succ_last, List.map_append,List.map_map,
      List.append_assoc,List.map_singleton,List.singleton_append]
    simp only [Prod.mk.injEq]
    exact ⟨rfl,by omega⟩

theorem series_eq (k : ℕ) : series k = (List.finRange k,1+8*k) := by
  rw [series,digits_eq,List.append_nil]
  have e : Fin.castLE (le_refl k) = id := rfl
  rw [e,List.map_id]

variable {α β γ : Type}

def row (f : α → β) : List α → List β × ℕ
  | [] => ([],1)
  | x::l =>
    let next := row f l
    (f x :: next.1, next.2+24)

theorem row_eq (f : α → β) (l : List α) :
    row f l = (l.map f, 1+24*l.length) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [row,ih,List.map_cons,List.length_cons]
    exact Prod.ext rfl (show 1+24*l.length+24=1+24*(l.length+1) by omega)

def grid (f : α → β → γ) (v : List β) : List α → List γ × ℕ
  | [] => ([],1)
  | x::l =>
    let a := row (f x) v
    let b := grid f v l
    (a.1 ++ b.1, a.2 + b.2 + 8*v.length + 5)

theorem grid_eq (f : α → β → γ) (v : List β) (u : List α) :
    grid f v u =
      (u.flatMap fun x => v.map (f x), 1+u.length*(6+32*v.length)) := by
  induction u with
  | nil => simp [grid]
  | cons a l ih =>
    rw [grid,row_eq,ih,List.flatMap_cons,List.length_cons]
    exact Prod.ext rfl (by dsimp; ring)

def third (l : List α) : List (Fin 3 → α) × ℕ :=
  let cols := grid Prod.mk l l
  let all := grid (fun a u => triple a u.1 u.2) cols.1 l
  (all.1,cols.2+all.2)

theorem third_eq (l : List α) :
    third l = (triples l, 2+12*l.length+32*l.length^2+32*l.length^3) := by
  rw [third,grid_eq,grid_eq]
  have count : (l.flatMap fun a => l.map (Prod.mk a)).length = l.length*l.length :=
    flat_len (fun _ => List.length_map _)
  apply Prod.ext
  · simp [triples,List.map_flatMap,List.map_map,Function.comp_def]
  · dsimp
    rw [count]
    ring

theorem third_cost {l : List α} (pos : 0<l.length) :
    (third l).2 ≤ 78 * (triples l).length := by
  rw [third_eq,triple_len]
  simp only
  have p : 1 ≤ l.length^3 := Nat.pow_pos pos
  have q : l.length ≤ l.length^3 := le_self_pow₀ pos (by decide)
  have r : l.length^2 ≤ l.length^3 := Nat.pow_le_pow_right pos (by decide)
  omega

end Generate
end ThinMatmul.Aspect.Splits.Mesh
