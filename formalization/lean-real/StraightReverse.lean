import StraightNet

/-! Reverse a linear addition circuit by summing the incoming weights
of every used result and propagating them to its two arguments. -/
namespace ThinMatmul.Straight
open Transpose (basis scatter)
open scoped Classical
noncomputable section
variable {A I J O : Type} {r : Bank A} {n : Nat}

abbrev Term (I A : Type) := Signal (Input I) × Signal A

def pull [DecidableEq I] (l : List (Term I A)) (a : A) (i : I) :=
  (l.map fun p => p.1 (basis i) * p.2 a).sum

def chosen (z : Signal (Input I)) (l : List (Term I A)) :=
  l.filter fun p => decide (p.1 = z)

def rest (z : Signal (Input I)) (l : List (Term I A)) :=
  l.filter fun p => decide (p.1 ≠ z)

def weight (l : List (Term I A)) (a : A) := (l.map fun p => p.2 a).sum

theorem split_length (z : Signal (Input I)) (l : List (Term I A)) :
    (chosen z l).length + (rest z l).length = l.length := by
  unfold chosen rest
  induction l with
  | nil => rfl
  | cons p l ih => by_cases eq : p.1 = z <;> simp [eq] at * <;> omega

theorem split_pull [DecidableEq I] (z : Signal (Input I)) (l : List (Term I A)) (a : A) (i : I) :
    pull l a i = z (basis i) * weight (chosen z l) a + pull (rest z l) a i := by
  unfold chosen rest pull weight
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases eq : p.1 = z <;> simp only [List.filter_cons,eq,ne_eq,not_true_eq_false,
      decide_false,decide_true,Bool.false_eq_true,ite_false,ite_true,List.map_cons,List.sum_cons,ih]
    · grind
    · simp; grind

theorem initial_pull [DecidableEq I] (l : List (Term I A))
    (z : r (fun _ => 0)) (h : ∀ p ∈ l, initial I p.1 ∧ r p.2) :
    Spent r l.length (fun s => Available s (pull l)) := by
  let key : Term I A → Option I := fun p => if e : ∃ i, p.1 = (fun x => x i) then
    some e.choose else none
  refine (scatter_ok l key (fun a p => p.2 a) z (fun i hi => (h i hi).2)).post ?_
  intro s _ q i
  have eq (a : A) : scatter key (fun p => p.2 a) l (some i) = pull l a i := by
    rw [Panel.scatter_sum]
    apply Panel.total_congr
    intro p hp
    unfold key
    split
    · rename_i e
      have t := e.choose_spec
      rw [congrFun t (basis i)]
      by_cases hit : i = e.choose <;> simp [basis,Transpose.put,hit,Ne.symm]
    rename_i e
    have t := (h p hp).1.resolve_right e
    rw [t]
    simp
  exact (funext eq) ▸ q (some i)

theorem Reach.reverse [DecidableEq I] {t : Bank (Input I)}
    (history : Reach (initial I) n t) (l : List (Term I A))
    (z : r (fun _ => 0)) (h : ∀ p ∈ l, t p.1 ∧ r p.2) :
    Spent r (l.length + 3*n) (fun s => Available s (pull l)) := by
  induction history generalizing r l with
  | refl => exact initial_pull l z h
  | @next t k _ x y fx fy b ih =>
    let w : Signal (Input I) := fun i => if b then x i-y i else x i+y i
    let p := chosen w l
    let q := rest w l
    let v := weight p
    let u := fun a => if b then 0-v a else v a
    let ll : List (Term I A) := (x,v)::(y,u)::q
    have eq : pull l = pull ll := by
      funext a i
      rw [split_pull w]
      change w (basis i) * v a + pull q a i =
        x (basis i) * v a + (y (basis i) * u a + pull q a i)
      unfold w u
      split <;> grind
    have sum : Spent r p.length (fun s => s v) :=
      Spent.total p (fun a t => t.2 a) z (fun t ht => (h t (List.mem_filter.mp ht).1).2)
    have neg : Spent r (p.length+1) (fun s => s v ∧ s u) := by
      refine sum.seq ?_
      intro s up hv
      unfold u
      cases b with
      | false => exact Spent.pure ⟨hv,hv⟩
      | true => exact (Spent.sub (up z) hv).post fun _ keep e => ⟨keep hv,e⟩
    rw [eq]
    refine Spent.relax (n:=p.length+1+(ll.length + 3*k)) (neg.seq ?_) ?_
    · intro s up h₀
      apply ih ll (up z)
      intro t ht
      simp only [ll,List.mem_cons] at ht
      rcases ht with rfl|rfl|e
      · exact ⟨fx,h₀.1⟩
      · exact ⟨fy,h₀.2⟩
      obtain ⟨mem,diff⟩ := List.mem_filter.mp e
      exact ⟨(h t mem).1.resolve_right (of_decide_eq_true diff),up (h t mem).2⟩
    simp only [ll,List.length_cons]
    have sz : p.length + q.length = l.length := split_length w l
    omega

def adjoint [DecidableEq I] (s : List O) (F : Input I → Input O) (y : Input O) (i : I) :=
  (s.map (fun o => F (basis i) o * y o)).sum

theorem Can.reverse [DecidableEq I] {F : Input I → Input O} (f : Can n F) (s : List O) :
    Can (s.length + 3*n) (adjoint s F) := by
  intro A r y zero hy
  obtain ⟨t,k,hk,h,g⟩ := f _ (initial I) (fun x => x) (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩)
  let l : List (Term I A) := s.map fun o => (fun x => F x o,fun a => y a o)
  have ready : ∀ p ∈ l, t p.1 ∧ r p.2 := by
    intro p hp
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp hp
    exact ⟨g o,hy o⟩
  have eq : pull l = (fun a => adjoint s F (y a)) := by
    funext a i
    simp only [pull,l,adjoint,List.map_map,Function.comp_def]
  have e := h.reverse l zero ready
  rw [eq,show l.length = s.length from List.length_map _] at e
  exact e.relax (by omega)

end
end ThinMatmul.Straight
