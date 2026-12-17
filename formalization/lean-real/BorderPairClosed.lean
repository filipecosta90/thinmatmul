import BorderPairLocal
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace ThinMatmul.Border.Paired
open Real Global Tail
variable {r p : ℕ} {P : Policy ℚ} {x : Tail.Mark} {c : List Tail.Move}

def erase : Tail.Mark → List Tail.Move → List Bool → List Bool
  | x,m::l,b::w => observed x m b :: erase (if b then m.aim else x) l w
  | _,_,_ => []
def finishAt : Tail.Mark → List Tail.Move → List Bool → Tail.Mark
  | x,m::l,b::w => finishAt (if b then m.aim else x) l w
  | x,_,_ => x

theorem erase_count (x : Tail.Mark) (c : List Tail.Move) (w : List Bool) :
    (erase x c w).count true ≤ w.count true := by
  induction c generalizing x w with
  | nil => simp [erase]
  | cons m l ih =>
    cases w with
    | nil => simp [erase]
    | cons b w =>
      have a := ih (if b then m.aim else x) w
      by_cases e : x=m.aim <;> cases b <;> simp [erase,observed,e] at a ⊢ <;> omega

theorem erase_bits (x : Tail.Mark) (c : List Tail.Move) (w : List Bool) (i : Fin 3) :
    bits i x c (erase x c w) = bits i x c w := by
  induction c generalizing x w with
  | nil => simp [bits]
  | cons m l ih =>
    cases w with
    | nil => simp [erase]
    | cons b w =>
      by_cases e : x=m.aim
      · simp [bits,erase,e,observed,pay,Dyad.mark,ih]
      simp [bits,erase,e,observed,ih]

theorem erase_exit (x : Tail.Mark) (c : List Tail.Move) (w : List Bool) :
    finishAt x c (erase x c w) = finishAt x c w := by
  induction c generalizing x w with
  | nil => simp [finishAt]
  | cons m l ih =>
    cases w with
    | nil => simp [erase]
    | cons b w =>
      by_cases e : x=m.aim <;> simp [finishAt,erase,e,observed,ih]

theorem Aligned.live (h : Aligned r P x c) (w : List Bool) (len : w.length = c.length) :
    erase x c w ∈ P.paths c.length := by
  induction c generalizing P x w with
  | nil => simp [erase,Policy.paths]
  | cons m l ih =>
    cases w with
    | nil => simp at len
    | cons b w =>
      rw [Aligned] at h
      obtain ⟨⟨p,pay⟩,g⟩ := h
      have step := ih (g b) w (Nat.succ.inj len)
      rw [erase,List.length_cons,Policy.paths]
      cases e : P.task [] with
      | none =>
        have k := pay.clear.mp e
        simpa only [observed,k,ite_true,List.mem_map,List.cons.injEq,exists_eq_right] using
          List.mem_map_of_mem step (f:=List.cons (observed x m b))
      | some a =>
        apply List.mem_append.mpr
        cases v : observed x m b
        · exact Or.inl (List.mem_map_of_mem (v ▸ step))
        · exact Or.inr (List.mem_map_of_mem (v ▸ step))

theorem Aligned.expect (h : Aligned r P x c) (f : List Bool → ℝ) :
    totalWeight (P.paths c.length) (fun b => P.tree.prob b*f b) =
      Tail.run (1/2) c (fun w => f (erase x c w)) := by
  induction c generalizing x P f with
  | nil => simp [erase,Policy.paths,Tree.mass,Tree.prob,totalWeight,Tail.run]
  | cons m l ih =>
    rw [Aligned] at h
    obtain ⟨⟨p,pay⟩,g⟩ := h
    have each (b : Bool) :
        totalWeight (((P.child b).paths l.length).map (b::·)) (fun b => P.tree.prob b*f b) =
        (if b then 1-(P.tree []).left else (P.tree []).left) *
        totalWeight ((P.child b).paths l.length) (fun w => (P.child b).tree.prob w*f (b::w)) := by
      rw [totalWeight.map]
      simp_rw [Tree.branch,mul_assoc]
      exact totalWeight.factor ..
    rw [List.length_cons,Policy.paths,Tail.run]
    by_cases e : x = m.aim
    · subst x
      rw [pay.clear.mpr rfl]
      change totalWeight _ _ = _
      have next := ih (g false) (fun w => f (false::w))
      simp only [observed,ite_self] at next
      rw [each,pay.left]
      simp only [erase,observed,ite_true,ite_self,Bool.false_eq_true,ite_false,next]
      ring
    cases a : P.task [] with
    | none => exact False.elim (e (pay.clear.mp a))
    | some v =>
      change totalWeight (_++_) _ = _
      rw [totalWeight.append,each,each,pay.left]
      have next (b : Bool) := ih (g b) (fun w => f (b::w))
      simp only [observed,ite_eq_right e] at next
      simp only [Bool.false_eq_true,ite_false,ite_true,ite_eq_right e,next,erase,observed]
      ring

end ThinMatmul.Border.Paired
