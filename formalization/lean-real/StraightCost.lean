import StraightUniversal

/-! A register invariant describes which integer-valued functions of
the initial arguments have already been computed. The instructions below
retain old results. This avoids charging for fan-out or permutations. -/
namespace ThinMatmul.Straight
variable {A I J O : Type} {n m : Nat}

abbrev Signal (A : Type) := A → Int
abbrev Bank (A : Type) := Signal A → Prop

abbrev Available (r : Bank A) (x : A → I → Int) :=
  ∀ i, r (fun a => x a i)

def Contains (r s : Bank A) := ∀ {f}, r f → s f

theorem Contains.trans {r s t : Bank A} (h : Contains r s) (g : Contains s t) :
    Contains r t := fun v => g (h v)

inductive Reach (r : Bank A) : Nat → Bank A → Prop
  | refl : Reach r 0 r
  | next {s : Bank A} {n : Nat} (p : Reach r n s) {x y : Signal A}
      (hx : s x) (hy : s y) (b : Bool) :
      Reach r (n+1) (fun v => s v ∨ v = fun i => if b then x i - y i else x i + y i)

theorem Reach.contains {r s : Bank A} (h : Reach r n s) : Contains r s := by
  induction h with
  | refl => exact fun x => x
  | next _ _ _ _ ih => exact fun x => Or.inl (ih x)

theorem Reach.seq {r s t : Bank A} (h : Reach r n s) (g : Reach s m t) : Reach r (n+m) t := by
  induction g with
  | refl => exact h
  | next _ x y b ih => exact ih.next x y b

def Spent (r : Bank A) (n : Nat) (P : Bank A → Prop) :=
  ∃ s k, k ≤ n ∧ Reach r k s ∧ P s

namespace Spent
variable {r : Bank A} {P Q : Bank A → Prop}
theorem pure (h : P r) : Spent r n P := ⟨r,0,Nat.zero_le _,.refl,h⟩

theorem relax (h : Spent r n P) (le : n ≤ m) : Spent r m P := by
  obtain ⟨s,k,hk,e,p⟩ := h
  exact ⟨s,k,Nat.le_trans hk le,e,p⟩

theorem post (h : Spent r n P) (g : ∀ s, Contains r s → P s → Q s) : Spent r n Q := by
  obtain ⟨s,k,hk,e,p⟩ := h
  exact ⟨s,k,hk,e,g s e.contains p⟩

theorem seq (h : Spent r n P) (g : ∀ s, Contains r s → P s → Spent s m Q) :
    Spent r (n+m) Q := by
  obtain ⟨s,k,hk,e,p⟩ := h
  obtain ⟨t,l,hl,f,q⟩ := g s e.contains p
  exact ⟨t,k+l,Nat.add_le_add hk hl,e.seq f,q⟩

theorem add {x y : Signal A} (hx : r x) (hy : r y) :
    Spent r 1 (fun s => s (fun i => x i + y i)) :=
  ⟨_,1,Nat.le_refl _,Reach.refl.next hx hy false,Or.inr rfl⟩

theorem sub {x y : Signal A} (hx : r x) (hy : r y) :
    Spent r 1 (fun s => s (fun i => x i - y i)) :=
  ⟨_,1,Nat.le_refl _,Reach.refl.next hx hy true,Or.inr rfl⟩

theorem many (l : List I) (price : I → Nat) (P : I → Bank A → Prop)
    (mono : ∀ i {r s}, Contains r s → P i r → P i s)
    (f : ∀ i ∈ l, ∀ s, Contains r s → Spent s (price i) (P i)) :
    Spent r (l.map price).sum (fun s => ∀ i ∈ l, P i s) := by
  induction l generalizing r with
  | nil => exact pure (by simp)
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons]
    refine seq (f i List.mem_cons_self _ (fun x => x)) ?_
    intro s rs pi
    obtain ⟨t,k,le,h,p⟩ := ih (r:=s)
      (fun j hj u su => f j (List.mem_cons_of_mem _ hj) u (rs.trans su))
    refine ⟨t,k,le,h,?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl|mem
    · exact mono j h.contains pi
    exact p j mem

theorem each (l : List I) (P : I → Bank A → Prop)
    (mono : ∀ i {r s}, Contains r s → P i r → P i s)
    (f : ∀ i ∈ l, ∀ s, Contains r s → Spent s n (P i)) :
    Spent r (l.length*n) (fun s => ∀ i ∈ l, P i s) := by
  simpa only [List.map_const',List.sum_replicate_nat] using many l (fun _ => n) P mono f

theorem total (l : List I) (f : A → I → Int) (z : r (fun _ => 0))
    (h : ∀ i ∈ l, r (fun a => f a i)) :
    Spent r l.length (fun s => s (fun a => (l.map (f a)).sum)) := by
  induction l with
  | nil => exact pure z
  | cons i l ih =>
    rw [List.length_cons]
    exact seq (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
      (fun _ up v => add (up (h i List.mem_cons_self)) v)

end Spent

def Can (n : Nat) (F : (I → Int) → O → Int) :=
  ∀ (A : Type) (r : Bank A) (x : A → I → Int), r (fun _ => 0) → Available r x →
    Spent r n (fun s => Available s (fun a => F (x a)))

namespace Can
variable {F : (I → Int) → J → Int} {G : (J → Int) → O → Int}

theorem relax (f : Can n F) (h : n ≤ m) : Can m F :=
  fun _ _ x z hx => (f _ _ x z hx).relax h

theorem seq (f : Can n F) (g : Can m G) : Can (n+m) (G ∘ F) := by
  intro A r x z hx
  exact (f _ _ x z hx).seq (fun s rs p => g _ s _ (rs z) p)

theorem congr (f : Can n F) {H : (I → Int) → J → Int}
    (e : ∀ x j, F x j = H x j) : Can n H :=
  funext (fun x => funext (e x)) ▸ f

end Can
end ThinMatmul.Straight
