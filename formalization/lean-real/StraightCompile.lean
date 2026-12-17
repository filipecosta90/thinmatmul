import StraightCost

/-! Convert a register invariant to actual code and back. -/
namespace ThinMatmul.Straight
variable {I J O : Type} {n m : Nat}
abbrev Input (I : Type) := I → Int

def initial (I : Type) : Bank (Input I) := fun f =>
  f = (fun _ => 0) ∨ ∃ i, f = (fun x => x i)

def safe (n : Nat) : Wire I → Prop
  | some (.inr i) => i < n
  | _ => True

def saved (l : List (Gate I)) : Bank (Input I) := fun f =>
  ∃ i, safe l.length i ∧ ∀ x, read x (l.foldl (step x) []) i = f x

theorem step_length {U : Type} [Lean.Grind.IntModule U] (x : I → U)
    (l : List (Gate I)) (s : List U) :
    (l.foldl (step x) s).length = s.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons g l ih =>
    rw [List.foldl_cons,ih]
    simp [step]
    omega

theorem read_keep (x : Input I) (s : List Int) (v : Int) (i : Wire I)
    (h : safe s.length i) : read x (s ++ [v]) i = read x s i := by
  rcases i with _ | (i|i)
  · rfl
  · rfl
  exact congrArg (fun w => w.getD 0) (List.getElem?_append_left (show i < s.length from h))

theorem Reach.compile {r : Bank (Input I)} (h : Reach (initial I) n r) :
    ∃ l : List (Gate I), l.length = n ∧ Contains r (saved l) := by
  induction h with
  | refl =>
    refine ⟨[],rfl,?_⟩
    rintro f (rfl | ⟨i,rfl⟩)
    · exact ⟨none,trivial,fun _ => rfl⟩
    exact ⟨some (.inl i),trivial,fun _ => rfl⟩
  | @next r n _ x y hx hy b ih =>
    obtain ⟨l,e,t⟩ := ih
    obtain ⟨i,_,ei⟩ := t hx
    obtain ⟨j,_,ej⟩ := t hy
    let g := (b,i,j)
    have len (x : Input I) : (l.foldl (step x) []).length = n := by simp [step_length,e]
    refine ⟨l ++ [g],by simp [e],?_⟩
    rintro f (w|rfl)
    · obtain ⟨k,hk,h⟩ := t w
      refine ⟨k,?_,fun a => ?_⟩
      · rcases k with _ | (_|k) <;> simp_all only [safe,List.length_append,List.length_cons,
          List.length_nil] <;> omega
      rw [List.foldl_append,List.foldl_cons,List.foldl_nil,step,read_keep,h]
      rwa [len,← e]
    · refine ⟨some (.inr n),by simp [safe,e],?_⟩
      intro a
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step,g,ei,ej]
      rw [read]
      rw [List.getElem?_append_right (Nat.le_of_eq (len a)),len,Nat.sub_self]
      rfl

theorem Can.compile {F : Input I → Input O} (f : Can n F) :
    ∃ P : Add I O, P.gates.length ≤ n ∧ P.eval = F := by
  obtain ⟨r,k,hk,h,p⟩ := f _ (initial I) (fun x => x) (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩)
  obtain ⟨l,rfl,ok⟩ := h.compile
  have e := fun o => ok (p o)
  refine ⟨⟨l,fun o => (e o).choose⟩,hk,?_⟩
  exact funext fun x => funext fun o => (e o).choose_spec.2 x

variable {A : Type} {r : Bank A} {x : A → Input I}

theorem read_has (z : r (fun _ => 0)) (hx : Available r x) {l : A → List Int}
    (hs : ∀ i : Nat, r (fun a => (l a)[i]?.getD 0)) (i : Wire I) :
    r (fun a => read (x a) (l a) i) := by
  rcases i with _ | (i|i)
  · exact z
  · exact hx i
  exact hs i

theorem snoc_ind {β : Type} {P : List β → Prop} (l : List β)
    (nil : P []) (snoc : ∀ l g, P l → P (l ++ [g])) : P l := by
  rw [← List.reverse_reverse l]
  generalize l.reverse = s
  induction s with
  | nil => exact nil
  | cons g s ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem steps (z : r (fun _ => 0)) (hx : Available r x) (l : List (Gate I)) :
    Spent r l.length (fun s => ∀ i : Nat, s (fun a =>
      (l.foldl (step (x a)) [])[i]?.getD 0)) := by
  induction l using snoc_ind with
  | nil => exact Spent.pure (fun i => by simpa using z)
  | snoc l g ih =>
    rw [List.length_append,List.length_cons,List.length_nil]
    refine ih.seq ?_
    intro s rs h
    have L := read_has (rs z) (x:=x) (fun i => rs (hx i)) h g.2.1
    have R := read_has (rs z) (x:=x) (fun i => rs (hx i)) h g.2.2
    refine ⟨_,1,Nat.le_refl _,Reach.refl.next L R g.1,?_⟩
    intro i
    have len (a : A) : (l.foldl (step (x a)) []).length = l.length := by simp [step_length]
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,step]
    by_cases lo : i < l.length
    · left
      have ee := fun a => List.getElem?_append_left (i:=i)
        (l₂:=[if g.1 then read (x a) (l.foldl (step (x a)) []) g.2.1 -
          read (x a) (l.foldl (step (x a)) []) g.2.2 else
          read (x a) (l.foldl (step (x a)) []) g.2.1 +
          read (x a) (l.foldl (step (x a)) []) g.2.2])
        (show i < (l.foldl (step (x a)) []).length by rwa [len])
      simp only [ee]
      exact h i
    by_cases hi : i = l.length
    · right
      funext a
      rw [List.getElem?_append_right (show (l.foldl (step (x a)) []).length ≤ i by rw [len];omega),
        len,hi,Nat.sub_self]
      rfl
    left
    have aux (a : A) (v : Int) : ((l.foldl (step (x a)) []) ++ [v])[i]? = none :=
      List.getElem?_eq_none (by rw [List.length_append,len,List.length_cons,List.length_nil]; omega)
    simp only [aux]
    exact rs z

theorem Add.can (P : Add I O) : Can P.gates.length P.eval := by
  intro A r x z hx
  refine (steps z hx P.gates).post ?_
  exact fun _ rs h o => read_has (rs z) (x:=x) (fun i => rs (hx i)) h (P.out o)

end ThinMatmul.Straight
