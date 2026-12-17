import StraightGreedy

namespace ThinMatmul.Sampler.Greedy
variable {I J : Type} [DecidableEq I]

private theorem initial (l : List I) (a : List J) (D : Nat) (test : List J → J → Bool)
    (e : Rect I J) :
    ways a test e (timeline l D) =
      (a.countP (test e.2)^D)^(l.countP (fun i => decide (i ∈ e.1))) *
      (a.length^D)^(l.length - (l.countP (fun i => decide (i ∈ e.1)))) := by
  induction l with
  | nil => simp [timeline,ways]
  | cons i l ih =>
    unfold ways timeline at *
    rw [List.flatMap_cons,List.map_append,List.prod_append,ih,List.map_replicate,
      List.prod_replicate_nat,List.countP_cons,List.length_cons]
    split
    · rename_i h
      rw [ite_eq_left (decide_eq_true h),Nat.pow_succ,Nat.add_sub_add_right]
      ac_rfl
    · rename_i h
      have le := List.countP_le_length (l:=l) (p:=fun i => decide (i ∈ e.1))
      simp only [h,decide_false,Bool.false_eq_true,ite_false,Nat.add_zero]
      rw [show l.length+1-l.countP (fun i => decide (i ∈ e.1)) =
        l.length-l.countP (fun i => decide (i ∈ e.1))+1 by omega,Nat.pow_succ]
      ac_rfl

theorem mass_timeline (l : List I) (a : List J) (D : Nat) (nd : l.Nodup)
    (test : List J → J → Bool) (E : List (Rect I J)) :
    mass a test E (timeline l D) =
      (E.map fun e => (instances l a D).countP (restrictTo l test e)).sum := by
  unfold mass
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  rw [initial,instances,restrictTo,event_count _ _ nd,word_count,words_length]

def select (l : List I) (a : List J) (D : Nat) (test : List J → J → Bool)
    (E : List (Rect I J)) :=
  run a test (timeline l D) E

theorem avoid_all {l : List I} {a : List J} {D : Nat} (nd : l.Nodup)
    (test : List J → J → Bool) {E : List (Rect I J)}
    (few : (E.map fun e => (instances l a D).countP (restrictTo l test e)).sum <
      (instances l a D).length) :
    let f := select l a D test E
    (∀ i ∈ l, (f i).length = D) ∧
      ∀ e ∈ E, ¬∀ i ∈ e.1, ∀ j ∈ f i, test e.2 j := by
  rw [← mass_timeline _ _ _ nd,instances_length,← timeline_length] at few
  obtain ⟨ok,h⟩ := complete _ _ _ _ few
  exact ⟨fun i hi => (ok i).trans (timeline_count _ _ nd _ hi),h⟩

def array (l : List I) (a : List J) (D k t : Nat) (test : List J → J → Bool) :=
  select l a D test (rectangles l a k t)

theorem avoids_rectangle [DecidableEq J] {l : List I} {a : List J}
    (D k t z : Nat) (hl : l.Nodup) (ha : a.Nodup) (test : List J → J → Bool)
    (cnt : ∀ r, r.Sublist a → r.length = t → a.countP (test r) = z)
    (perm : ∀ r s, r.Perm s → ∀ i, test r i = test s i)
    (few : (sets l k).length * (sets a t).length *
           (z ^ (D*k) * a.length ^ (D*(l.length-k))) < a.length ^ (D*l.length)) :
    let f := array l a D k t test
    (∀ i ∈ l, (f i).length = D) ∧
      ∀ s : List I, s.Nodup → s ⊆ l → s.length = k →
      ∀ r : List J, r.Nodup → r ⊆ a → r.length = t →
        ¬ ∀ i ∈ s, ∀ j ∈ f i, test r j := by
  rw [← instances_length,← rect_sum _ D k t z hl test cnt] at few
  obtain ⟨ok,no⟩ := avoid_all hl test few
  refine ⟨ok,?_⟩
  intro s ns ss sk r nr sr rt all
  obtain ⟨u,hu,pu⟩ := canon hl ns ss
  obtain ⟨v,hv,pv⟩ := canon ha nr sr
  obtain ⟨su,ul⟩ := sets_spec.mp hu
  obtain ⟨sv,vl⟩ := sets_spec.mp hv
  apply no (u,v) (mem_rectangles.mpr ⟨su,ul.trans sk,sv,vl.trans rt⟩)
  intro i hi j hj
  rw [perm v r pv]
  exact all i (pu.mem_iff.mp hi) j hj

end ThinMatmul.Sampler.Greedy
