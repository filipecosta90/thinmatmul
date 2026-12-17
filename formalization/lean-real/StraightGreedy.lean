import ThinMatmul.Sampler
import ThinMatmul.SamplerGraph

/-! Deterministic packet construction by integer conditional expectations.
The visited rows are fixed, with one visit per draw. Only still-possible
rectangles survive a visit. A rectangle's weight counts completions. -/
namespace ThinMatmul.Sampler.Greedy
variable {I J : Type} [DecidableEq I]

abbrev Rect (I J : Type) := List I × List J

def timeline (l : List I) (D : Nat) := l.flatMap fun i => List.replicate D i

omit [DecidableEq I] in
theorem timeline_length (l : List I) (D : Nat) : (timeline l D).length = D*l.length := by
  induction l <;> simp [timeline, *,Nat.mul_succ,Nat.add_comm,List.length_flatMap,
    List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem timeline_count (l : List I) (D : Nat) (nd : l.Nodup) (i : I) (hi : i ∈ l) :
    (timeline l D).count i = D := by
  rw [timeline,List.count_flatMap]
  simp only [Function.comp_def,List.count_replicate,beq_iff_eq]
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    have h := List.nodup_cons.mp nd
    by_cases e : i = a
    · subst a
      rw [List.map_cons,List.sum_cons,ite_eq_left rfl]
      suffices (l.map (fun b => if b = i then D else 0)).sum = 0 by omega
      rw [List.map_congr_left (g:=fun _ => 0) (by intro j hj; simp [show j ≠ i by grind])]
      simp [List.map_const',List.sum_replicate_nat]
    · simp [Ne.symm e,ih h.2 (by simpa [e] using hi)]

variable (a : List J) (test : List J → J → Bool)

def keep (e : Rect I J) (i : I) (j : J) := !decide (i ∈ e.1) || test e.2 j

def left (E : List (Rect I J)) (i : I) (j : J) := E.filter fun e => keep test e i j

def ways (e : Rect I J) (t : List I) :=
  (t.map fun i => if i ∈ e.1 then a.countP (test e.2) else a.length).prod

def mass (E : List (Rect I J)) (t : List I) := (E.map fun e => ways a test e t).sum

private theorem indicators (l : List J) (pass : J → Bool) (k : Nat) :
    (l.map fun j => if pass j then k else 0).sum = l.countP pass * k := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.countP_cons]
    cases pass j <;> simp [Nat.succ_mul,Nat.add_comm]

private theorem split_score (e : Rect I J) (i : I) (t : List I) :
    (a.map fun j => if keep test e i j then ways a test e t else 0).sum =
      ways a test e (i::t) := by
  rw [indicators a (keep test e i)]
  suffices a.countP (keep test e i) = if i ∈ e.1 then a.countP (test e.2) else a.length by
    rw [this,ways,ways,List.map_cons,List.prod_cons]
  by_cases h : i ∈ e.1
  · rw [ite_eq_left h]; congr 1; funext j; simp [keep,h]
  · simp [keep,h]

private theorem sum_pair (l : List J) (f g : J → Nat) :
    (l.map fun j => f j+g j).sum = (l.map f).sum + (l.map g).sum := by
  induction l <;> simp [*] <;> omega

theorem split_mass (E : List (Rect I J)) (i : I) (t : List I) :
    (a.map fun j => mass a test (left test E i j) t).sum = mass a test E (i::t) := by
  induction E with
  | nil => simp [left,mass,List.map_const',List.sum_replicate_nat]
  | cons e E ih =>
    have eq (j : J) : mass a test (left test (e::E) i j) t =
        (if keep test e i j then ways a test e t else 0) + mass a test (left test E i j) t := by
      unfold left mass
      rw [List.filter_cons]
      split <;> simp
    simp only [eq]
    rw [sum_pair,split_score,ih,mass,mass,List.map_cons,List.sum_cons]

def good (E : List (Rect I J)) (i : I) (t : List I) (j : J) :=
  decide (mass a test (left test E i j) t < a.length^t.length)

def run : List I → List (Rect I J) → I → List J
  | [],_ => fun _ => []
  | i::t,E =>
    match a.find? (good a test E i t) with
    | none => fun _ => []
    | some j =>
      let v := run t (left test E i j)
      fun k => if k=i then j :: v k else v k

private theorem lower (l : List J) (f : J → Nat) (n : Nat) (h : ∀ j ∈ l, n ≤ f j) :
    n*l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add (h j List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem complete (t : List I) (E : List (Rect I J))
    (h : mass a test E t < a.length^t.length) :
    (∀ i, (run a test t E i).length = t.count i) ∧
    (∀ e ∈ E, ¬∀ i ∈ e.1, ∀ j ∈ run a test t E i, test e.2 j) := by
  induction t generalizing E with
  | nil =>
    have eq : mass a test E [] = E.length := by
      simp [mass,ways,List.map_const',List.sum_replicate_nat]
    rw [eq,List.length_nil,Nat.pow_zero] at h
    have : E = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [run,this]
  | cons i t ih =>
    rw [← split_mass,List.length_cons,Nat.pow_succ] at h
    generalize q : a.find? (good a test E i t) = ans
    cases ans with
    | none =>
      have bad := List.find?_eq_none.mp q
      apply False.elim (Nat.not_le.mpr h (lower _ _ _ ?_))
      intro j hj
      simpa [good] using bad j hj
    | some j =>
      obtain ⟨cnt,avoid⟩ := ih (left test E i j) (by have g := List.find?_some q; exact of_decide_eq_true g)
      have eq (k : I) : run a test (i::t) E k =
          if k=i then j::run a test t (left test E i j) k else run a test t (left test E i j) k := by
        rw [run,q]
      constructor
      · intro k
        by_cases p : k = i
        · subst k
          simp [eq,cnt]
        · simp [eq,cnt,p,Ne.symm p]
      · intro e he all
        have yes : keep test e i j := by
          by_cases mem : i ∈ e.1
          · have y := all i mem j (by simp [eq])
            simp [keep,y]
          · simp [keep,mem]
        apply avoid e (List.mem_filter.mpr ⟨he,yes⟩)
        intro k hk z hz
        apply all k hk z
        rw [eq]
        split <;> simp [hz]

end ThinMatmul.Sampler.Greedy
