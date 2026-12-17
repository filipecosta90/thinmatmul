import TraceTable
import TraceProbe

/-! Total charge over the rectangular search. We charge the full
list of triples even when an earlier trial has already passed. -/
namespace ThinMatmul.Cascade.Compile
variable {X : Type _} {n n₁ n₂ L C a b N K : ℕ}

theorem sum_bounded (l : List X) (f : X → ℕ) (h : ∀ x ∈ l, f x ≤ K) :
    (l.map f).sum ≤ l.length*K := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ K]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

abbrev Triple (n n₁ n₂ C L : ℕ) :=
  Station n C L × Station n₁ C L × Station n₂ C L

def Menu.stations (M : Menu n n₁ n₂ C L) :=
  cross M.top (cross M.mid M.bot Prod.mk) Prod.mk

def trialList (M : Menu n n₁ n₂ C L) (p : Triple n n₁ n₂ C L) : Runtime 3 :=
  runThree M.cap M.price p.1 p.2.1 p.2.2

theorem trialList_mem (M : Menu n n₁ n₂ C L) (p : Triple n n₁ n₂ C L)
    (h : p ∈ M.stations) : trialList M p ∈ M.routines := by
  obtain ⟨a,ha,w⟩ := List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp w
  exact mem_cross _ ha hb

def Triple.cost (p : Triple n n₁ n₂ C L) (N : ℕ) :=
  p.1.cap N + p.2.1.cap N + p.2.2.cap N

def amount (M : Menu n n₁ n₂ C L) (a b : ℕ) (p : Triple n n₁ n₂ C L) (xs : List Entry) :=
  probes p.1 p.2.1 p.2.2 xs + match trialList M p a b xs with
    | none => 0
    | some out => out.plan.emit.P.work

def Machine.recordCost (M : Machine) (a b : ℕ) :=
  (M.table.stations.map fun p =>
    ((trials 3 (a*b)).map (amount M.table a b p)).sum).sum

def Machine.recordBound (M : Machine) (D N : ℕ) :=
  (M.table.stations.map fun p =>
    (8*N+1)^15 * (Triple.cost p (8*N) + envelope D (8*N) 3)).sum

/-- The right side is a sum of polynomials over a fixed finite list.
It accounts for integer score tests, path coefficients, packet selection and emitted
arithmetic gates, including the programs rejected by the size test. -/
theorem Machine.record_bound (M : Machine) :
    ∃ D, ∀ a b, 0 < a → 0 < b → M.recordCost a b ≤ M.recordBound D (a*b) := by
  obtain ⟨D,H⟩ := M.every_trial
  refine ⟨D,?_⟩
  intro a b ha hb
  unfold recordCost recordBound
  suffices ∀ l : List (Triple M.n M.mid M.bot M.J M.L), (∀ p ∈ l, p ∈ M.table.stations) →
      (l.map fun p => ((trials 3 (a*b)).map (amount M.table a b p)).sum).sum ≤
        (l.map fun p => (8*(a*b)+1)^15 * (Triple.cost p (8*(a*b)) + envelope D (8*(a*b)) 3)).sum from
    this _ (fun _ h => h)
  intro l sub
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ (ih fun x hx => sub _ (List.mem_cons_of_mem _ hx))
    refine le_trans ?_ (Nat.mul_le_mul_right _ (trials_three a b))
    apply sum_bounded
    intro xs hx
    unfold amount
    apply Nat.add_le_add (probes_le _ _ _ hx)
    split
    · exact Nat.zero_le _
    · next out eq => exact H a b ha hb _ (trialList_mem _ _ (sub _ List.mem_cons_self)) _ hx out eq

end ThinMatmul.Cascade.Compile
