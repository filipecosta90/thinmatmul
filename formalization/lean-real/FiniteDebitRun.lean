import FiniteDebit

/-! Short-circuit the search at the same tests as Machine.execute. Only
the depth table lookups actually performed contribute to this fee. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n n₁ n₂ C L d a b K W R : ℕ}

namespace Meter

abbrev Run (d : ℕ) := (a b : ℕ) → List Entry → Option (Output a b d) × ℕ

def strip (t : Run d) : Runtime d := fun a b xs => (t a b xs).1

def stop : Run 0 := fun a b _ => (some (.zero a b),0)

/-- Reject a malformed record before descending to the remaining levels. -/
def step (A : ℝ) (e : A = catalogCost L C) (p : Station n C L) (t : Run d) : Run (d+1) :=
  fun a b xs => match xs with
  | [] => (none,0)
  | (q,u,v,h,w)::rest =>
    if large : Φ n ≤ q then
      let r : Realized n q L p.label A × ℕ := e.symm ▸ p.priced q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0<h ∧ 0<w ∧ a ≤ h*r.1.F.x*u ∧ b ≤ w*r.1.F.y*v then
        let tail := t h w rest
        (tail.1.map (fun f => f.append r.1 a b u v good),r.2 + tail.2)
      else (none,r.2)
    else (none,0)

theorem strip_step (A : ℝ) (e : A = catalogCost L C) (p : Station n C L) (t : Run d) :
    strip (step A e p t) = extend (rated A e p) (strip t) := by
  subst A
  unfold rated
  funext a b xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    obtain ⟨q,u,v,h,w⟩ := x
    simp only [strip,step,Station.priced_eq,extend]
    split
    · split <;> rfl
    · rfl

theorem step_bound (A : ℝ) (e : A = catalogCost L C) (p : Station n C L) (t : Run d) (a b : ℕ) (x : Entry) (xs : List Entry) :
    (step A e p t a b (x::xs)).2 ≤ p.lookup x.1 + (t x.2.2.2.1 x.2.2.2.2 xs).2 := by
  subst A
  obtain ⟨q,u,v,h,w⟩ := x
  simp only [step]
  split
  · next large =>
    split
    · rw [Station.fee_eq]
    · exact (p.fee_eq _ large).trans_le (Nat.le_add_right _ _)
  · exact Nat.zero_le _

variable (M : Menu n n₁ n₂ C L)

def triple (p : Triple n n₁ n₂ C L) : Run 3 :=
  step M.cap M.price p.1 (step M.cap M.price p.2.1 (step M.cap M.price p.2.2 stop))

theorem strip_triple (p : Triple n n₁ n₂ C L) :
    strip (triple M p) = trialList M p := by
  unfold triple
  rw [strip_step,strip_step,strip_step]
  rfl

theorem triple_bound (p : Triple n n₁ n₂ C L) (a b : ℕ) {xs : List Entry}
    (hit : xs ∈ trials 3 (a*b)) : (triple M p a b xs).2 ≤ Triple.lookup p xs := by
  obtain ⟨_,_,_,_,_,xs,rfl,_,_,_,_,_,hit,amp⟩ := unroll hit (N:=8*(a*b)) le_rfl
  obtain ⟨_,_,_,_,_,xs,rfl,_,_,_,_,_,hit,amp⟩ := unroll hit amp
  obtain ⟨_,_,_,_,_,xs,rfl,_,_,_,_,_,_,_⟩ := unroll hit amp
  rw [Triple.lookup]
  conv_rhs => rw [Nat.add_assoc]
  refine (step_bound M.cap M.price _ _ _ _ _ _).trans (Nat.add_le_add_left ?_ _)
  refine (step_bound M.cap M.price _ _ _ _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact (step_bound M.cap M.price _ stop _ _ _ _).trans_eq (Nat.add_zero _)

def searchPaid (t : Run d) (a b K W R : ℕ) :
    List (List Entry) → Option (Answer a b d K W R) × ℕ
  | [] => (none,0)
  | x::xs =>
    let result := t a b x
    match result.1.bind (check K W R) with
    | some p => (some p,result.2)
    | none =>
      let tail := searchPaid t a b K W R xs
      (tail.1,result.2 + tail.2)

theorem search_eq (t : Run d) (a b K W R : ℕ) (xs : List (List Entry)) :
    (searchPaid t a b K W R xs).1 = search (strip t) a b K W R xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [searchPaid,search,← ih]
    simp only [strip]
    cases (t a b x).1.bind (check K W R) <;> rfl

theorem search_bound (p : Triple n n₁ n₂ C L) (a b K W R : ℕ) (l : List (List Entry))
    (sub : ∀ x ∈ l, x ∈ trials 3 (a*b)) :
    (searchPaid (triple M p) a b K W R l).2 ≤ (l.map (Triple.lookup p)).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := triple_bound M p a b (sub x List.mem_cons_self)
    have tail := ih (fun y hy => sub y (List.mem_cons_of_mem _ hy))
    rw [searchPaid,List.map_cons,List.sum_cons]
    simp only
    split
    · exact hx.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add hx tail

end Meter
end ThinMatmul.Cascade.Compile
