import ThinMatmul.ReaderPolicyHeld

/-!
# Acceptance and uniqueness on all three legs

The same held rank and visible classes cannot arise from two histories
on the same leg. Conversely, a complete run of the local tests is
the execution of a unique ranked history.
-/
namespace ThinMatmul.ReaderPolicy
open PackedHistory
variable {R : Type} {B : Nat} {b : Batch} {l : List Batch}

def recover (a : Fin 3) (h : Held) (x : Bits R) :
    {l : List Batch} → Policy R l → Nat → Option (List (List R))
  | [], _, _ => some []
  | _::l, (A,P), t => (choose a h l A (x t)).bind fun v =>
    (recover a h x (P v) (t+1)).map (v :: ·)

theorem recover_exact (a : Fin 3) (h : Held) (x : Bits R)
    (P : Policy R l) (w : History l) (t : Nat) (e : Matches a h x P w t) :
    recover a h x P t = some (execute P w) := by
  induction l generalizing t with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    have c : choose a h l A (x t) = some (A.exchange r) :=
      choose_exact a h x (l := l) (b := b) (A,P) (r,w) t e
    rw [recover,c,Option.bind_some,ih _ _ _ e.2.2]
    rfl

theorem choose_sound (a : Fin 3) (h : Held) (x : Bits R)
    (l : List Batch) (A : Active R b) (t : Nat) (v : List R)
    (c : choose a h l A (x t) = some v) :
    ∃ r : Rank b, v = A.exchange r ∧ (a = b.held → h b l = some r) ∧
      (a ≠ b.held → ∀ z ∈ A.roots, x t z = true ↔ z ∈ A.exchange r) := by
  unfold choose at c
  split at c
  · rename_i hold
    obtain ⟨r,ok,rfl⟩ := Option.map_eq_some_iff.mp c
    exact ⟨r,rfl,fun _ => ok,fun read => (read hold).elim⟩
  · rename_i read
    split at c
    · rename_i ok
      obtain ⟨r,e⟩ := A.decode List.filter_sublist ok
      refine ⟨r,(Option.some.inj c).symm.trans e.symm,fun hold => (read hold).elim,?_⟩
      intro _ z hz; rw [e,List.mem_filter]; simp [hz]
    · contradiction

theorem recover_iff (a : Fin 3) (h : Held) (x : Bits R)
    (P : Policy R l) (t : Nat) (u : List (List R)) :
    recover a h x P t = some u ↔ ∃ w, Matches a h x P w t ∧ execute P w = u := by
  constructor
  · induction l generalizing t u with
    | nil => exact fun e => ⟨(),trivial,Option.some.inj e⟩
    | cons b l ih =>
      obtain ⟨A,P⟩ := P
      intro e
      rw [recover] at e
      obtain ⟨v,c,e⟩ := Option.bind_eq_some_iff.mp e
      obtain ⟨r,rfl,hold,read⟩ := choose_sound a h x l A t v c
      obtain ⟨v,ok,rfl⟩ := Option.map_eq_some_iff.mp e
      obtain ⟨w,mem,rfl⟩ := ih _ _ _ ok
      exact ⟨(r,w),⟨hold,read,mem⟩,rfl⟩
  · rintro ⟨w,e,rfl⟩; exact recover_exact a h x P w t e

theorem recover_unique (a : Fin 3) (h : Held) (x : Bits R)
    (P : Policy R l) (w v : History l) (t : Nat)
    (ew : Matches a h x P w t) (ev : Matches a h x P v t) : w = v :=
  execute_injective P (Option.some.inj ((recover_exact _ _ _ _ _ _ ew).symm.trans
    (recover_exact _ _ _ _ _ _ ev)))

theorem recover_packed (hb : 4 ≤ B) (p : PackedHistory.Columns)
    (a : Fin 3) (x : Bits R) (P : Policy R l) (w : History l)
    (e : Branches a x P w 0) :
    recover a (decode B (numbers B p w a)) x P 0 = some (execute P w) :=
  recover_exact _ _ _ _ _ _ (matches_packed hb p a x P w 0 e)

theorem packed_unique (hb : 4 ≤ B) (p : PackedHistory.Columns)
    (a : Fin 3) (x : Bits R) (P : Policy R l) (w v : History l)
    (e : Branches a x P w 0) (f : Branches a x P v 0)
    (same : numbers B p w a = numbers B p v a) : w = v := by
  have m := matches_packed hb p a x P w 0 e
  rw [same] at m
  exact recover_unique _ _ _ _ _ _ _ m (matches_packed hb p a x P v 0 f)

theorem triples (hb : 4 ≤ B) (x : Triple (Bits R)) (P : Policy R l)
    (w : Triple (History l)) (e : ∀ a, Branches a (x a) P (w a) 0) :
    let X := inputs B empty w
    ∀ a, recover a (decode B (X a)) (x a) P 0 = some (execute P (w a)) ∧
      ∀ t, inspect a (decode B (X a)) (x a) P [] 0 t = ideal P (w a) [] t :=
  fun a => ⟨recover_packed hb empty a _ _ _ (e a),packed_frames hb empty a _ _ _ (e a)⟩

/-- A local class is specified only on a reading batch and an active
root. Inactive roots and padding may carry any other classes. -/
theorem branches_iff (a : Fin 3) (x : Bits R) (P : Policy R l) (w : History l)
    (u : List (List R)) (t : Nat) :
    Branches a x P w t ↔ ∀ j f, ideal P w u j = some f →
      ∀ z, f.reads a z → (x (t+j) z = true ↔ z ∈ (execute P w)[j]?.getD []) := by
  induction l generalizing t u with
  | nil =>
    constructor
    · intro _ j f h; contradiction
    · intro _; trivial
  | cons b l ih =>
    obtain ⟨A,P⟩ := P
    obtain ⟨r,w⟩ := w
    let v := A.exchange r
    have step := ih (P v) w (u ++ [v]) (t+1)
    constructor
    · rintro ⟨read,next⟩ j f eq z hz
      cases j with
      | zero =>
        obtain rfl := Option.some.inj eq
        exact read hz.1 z hz.2
      | succ j =>
        rw [show t+(j+1) = t+1+j by omega]
        exact step.mp next j f eq z hz
    · intro h
      refine ⟨fun read z hz => h 0 ⟨u,b,A.roots⟩ rfl z ⟨read,hz⟩,step.mpr ?_⟩
      intro j f eq z hz
      rw [show t+1+j = t+(j+1) by omega]
      exact h (j+1) f eq z hz

end ThinMatmul.ReaderPolicy
