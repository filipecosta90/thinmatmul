import BorderBudget

/-! Couple independent tosses to the actual branch law. A toss aimed
at the current output has no effect and is represented by the sole
legal child, even when the independent coin reports success. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace ThinMatmul.Border.Dyad
open Refresh
abbrev Script := List (ℝ × Fin 3)
variable {r : ℕ} {P : Policy ℚ} {x : Fin 3} {l : Script}

def observes (x y : Fin 3) (b : Bool) := if x = y then false else b

def erase : Fin 3 → Script → List Bool → List Bool
  | x, (_,y)::l, b::w => observes x y b :: erase (if b then y else x) l w
  | _, _, _ => []

abbrev mark (x y i : Fin 3) := x ≠ y ∧ i ≠ x ∧ i ≠ y

structure Matches (r : ℕ) (P : Policy ℚ) (x y : Fin 3) (p : ℝ) : Prop where
  positive : 0 < p
  small : p ≤ 1/2
  minimum : 1/(2*(r:ℝ)) ≤ p
  clear : P.task [] = none ↔ x = y
  left : (P.tree []).left = if x = y then 1 else 1-p
  active : ∀ i, x ≠ y → ((P.tree []).held = i ↔ mark x y i)
  factor : ∀ (b : Bool) (i : Fin 3), P.factor i b =
    if mark x y i then (if b then p else 1)/(1-p) else 1

def Sync (r : ℕ) : Policy ℚ → Fin 3 → Script → Prop
  | _, _, [] => True
  | P, x, (p,y)::l => Matches r P x y p ∧
      ∀ b : Bool, Sync r (P.child (observes x y b)) (if b then y else x) l

theorem erase_output (x : Fin 3) (l : Script) (w : List Bool) :
    output x l (erase x l w) = output x l w := by
  induction l generalizing x w with
  | nil => simp [output]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases w with
    | nil => simp [erase]
    | cons b w =>
      by_cases e : x = y <;> simp [erase,output,observes,e,ih]

theorem erase_swap (i x : Fin 3) (l : Script) (w : List Bool) :
    exchanges i x l (erase x l w) = exchanges i x l w := by
  induction l generalizing x w with
  | nil => simp [exchanges]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases w with
    | nil => simp [erase]
    | cons b w =>
      by_cases e : x = y <;> simp [erase,exchanges,observes,e,ih]

theorem erase_score (i x : Fin 3) (l : Script) (w : List Bool) :
    score i x l (erase x l w) = score i x l w := by
  induction l generalizing x w with
  | nil => simp [score]
  | cons h l ih =>
    rcases h with ⟨p,y⟩
    cases w with
    | nil => simp [erase]
    | cons b w =>
      by_cases e : x = y <;> simp [erase,score,observes,e,ih]

theorem Sync.live (h : Sync r P x l) (w : List Bool) (len : w.length = l.length) :
    erase x l w ∈ P.paths l.length := by
  induction l generalizing P x w with
  | nil => simp [erase,Policy.paths]
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    cases w with
    | nil => simp at len
    | cons b w =>
      rw [Sync] at h
      have step := ih (h.2 b) w (Nat.succ.inj len)
      rw [erase,List.length_cons,Policy.paths]
      cases e : P.task [] with
      | none =>
        have k := h.1.clear.mp e
        simpa only [observes,k,ite_true,List.mem_map,List.cons.injEq,exists_eq_right] using
          List.mem_map_of_mem step (f:=List.cons (observes x y b))
      | some m =>
        apply List.mem_append.mpr
        cases v : observes x y b
        · exact Or.inl (List.mem_map_of_mem (v ▸ step))
        · exact Or.inr (List.mem_map_of_mem (v ▸ step))

theorem Sync.expect (h : Sync r P x l) (f : List Bool → ℝ) :
    totalWeight (P.paths l.length) (fun b => P.tree.prob b*f b) =
      fixed l (fun w => f (erase x l w)) := by
  induction l generalizing x P f with
  | nil => simp [erase,Policy.paths,Tree.mass,Tree.prob,totalWeight,fixed]
  | cons a l ih =>
    rcases a with ⟨p,y⟩
    rw [Sync] at h
    have each (b : Bool) :
        totalWeight (((P.child b).paths l.length).map (b::·)) (fun b => P.tree.prob b*f b) =
        (if b then 1-(P.tree []).left else (P.tree []).left) *
        totalWeight ((P.child b).paths l.length) (fun w => (P.child b).tree.prob w*f (b::w)) := by
      rw [totalWeight.map]
      simp_rw [Tree.branch,mul_assoc]
      exact totalWeight.factor ..
    rw [List.length_cons,Policy.paths,fixed]
    by_cases e : x = y
    · subst y
      rw [h.1.clear.mpr rfl]
      change totalWeight _ _ = _
      have next := ih (h.2 false) (fun w => f (false::w))
      simp only [observes,ite_self] at next
      rw [each,h.1.left]
      simp only [erase,observes,ite_true,ite_self,Bool.false_eq_true,ite_false,next]
      ring
    cases a : P.task [] with
    | none => exact False.elim (e (h.1.clear.mp a))
    | some m =>
      change totalWeight (_++_) _ = _
      rw [totalWeight.append,each,each,h.1.left]
      have next (b : Bool) := ih (h.2 b) (fun w => f (b::w))
      simp only [observes,ite_eq_right e] at next
      simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_right e,next,erase,observes]
      ring

end ThinMatmul.Border.Dyad
