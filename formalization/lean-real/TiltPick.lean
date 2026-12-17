import TiltEntrance

/-! A guarded trial that permits a different row multiplier at the root. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6800
namespace ThinMatmul.Cascade.Compile.Guarded.First
open BudgetTransfer ShortListScale Real Filter
variable {A C D ρ δ x y z H S E w : ℝ} {M q n u v L m d r t : ℕ}


variable {a b K : ℕ}

abbrev Candidate (a b K : ℕ) := { p : Output a b 3 // K ≤ p.k }

def accept (K : ℕ) (p : Output a b 3) : Option (Candidate a b K) :=
  if ok : K ≤ p.k then some ⟨p,ok⟩ else none

def price (p : Candidate a b K) := p.val.plan.emit.P.work

def prefer : Option (Candidate a b K) → Option (Candidate a b K) → Option (Candidate a b K)
  | none,r => r
  | some p,none => some p
  | some p,some q => if price p ≤ price q then some p else some q

def Under (e : Option (Candidate a b K)) (B : ℝ) :=
  ∃ p, e = some p ∧ (price p:ℝ) ≤ B

theorem prefer_le {e f : Option (Candidate a b K)} (h : Under e H ∨ Under f H) :
    Under (prefer e f) H := by
  have yes (p : Candidate a b K) : Under (some p) H ↔ (price p:ℝ) ≤ H := by
    simp only [Under,Option.some.injEq,exists_eq_left']
  have no : ¬ Under (a:=a) (b:=b) (K:=K) none H := by rintro ⟨_,h,_⟩; contradiction
  cases e <;> cases f <;> simp only [prefer,no,yes,false_or,or_false] at h ⊢
  · exact h
  · exact h
  · split <;> rw [yes]
    · rename_i le
      exact h.elim id fun y => (Nat.cast_le.mpr le).trans y
    · rename_i lt
      exact h.elim (fun x => (Nat.cast_le.mpr (le_of_not_ge lt)).trans x) id

def least (k : ℕ) (l : List (Option (Candidate a b k))) :=
  l.foldr prefer none

theorem take_le {l : List (Option (Candidate a b K))} {p : Option (Candidate a b K)}
    (hit : p ∈ l) (bound : Under p H) : Under (least K l) H := by
  induction l with
  | nil => simp at hit
  | cons q l ih =>
    apply prefer_le
    rcases List.mem_cons.mp hit with rfl|mem
    · exact Or.inl bound
    · exact Or.inr (ih mem)

def pick (K : ℕ) (get : Runtime 3) (levels : List ℕ) (a b : ℕ) :=
  least K ((trials levels (a*b)).map (fun xs => (get a b xs).bind (accept K)))

theorem Witness.choose {get : Runtime 3} {ns : List ℕ}
    (h : Witness get ns ρ x H S E)
    (width : (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E)) :
    Under (pick K get ns (rows ρ x) (cols ρ x)) (vol x*H) := by
  obtain ⟨xs,mem,p,ok,c,w⟩ := h _ le_rfl
  have hp := p.pos
  have k : K ≤ p.k := Nat.cast_le.mp (width.trans ((le_logb_iff_rpow_le (by norm_num)
    (by positivity)).mp w))
  apply take_le (List.mem_map_of_mem (f:=fun xs => (get (rows ρ x) (cols ρ x) xs).bind
    (accept K)) mem)
  refine ⟨⟨p,k⟩,?_,c.work⟩
  simp [ok,accept,k]

end ThinMatmul.Cascade.Compile.Guarded.First
