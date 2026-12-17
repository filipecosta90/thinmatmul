import CatalogResult

/-! Search for a common witness under integer width and gate limits.
Every output carries its own proof of correctness. -/
namespace ThinMatmul.Cascade.Compile
open Real BudgetTransfer ShortListScale
variable {L d a b K W R : ℕ} {ρ A x H S E : ℝ}

abbrev Answer (a b d K W R : ℕ) := {p : Output a b d //
  K ≤ p.k ∧ p.plan.emit.P.work ≤ W ∧ p.plan.emit.P.products ≤ R}

def check (K W R : ℕ) (p : Output a b d) : Option (Answer a b d K W R) :=
  if h : K ≤ p.k ∧ p.plan.emit.P.work ≤ W ∧ p.plan.emit.P.products ≤ R then
    some ⟨p,h⟩
  else none

def Book.search (t : Book L ρ A d) (a b K W R : ℕ) :
    List (List Entry) → Option (Answer a b d K W R)
  | [] => none
  | x::xs =>
    match (t.run a b x).bind (check K W R) with
    | some p => some p
    | none => t.search a b K W R xs

def Book.choose (t : Book L ρ A d) (a b K W R : ℕ) :=
  t.search a b K W R (trials d (a*b))

theorem Book.find (t : Book L ρ A d) (p : Output a b d)
    (xs : List Entry) (ok : t.run a b xs = some p)
    (good : K ≤ p.k ∧ p.plan.emit.P.work ≤ W ∧ p.plan.emit.P.products ≤ R)
    (l : List (List Entry)) (mem : xs ∈ l) :
    ∃ u, t.search a b K W R l = some u := by
  induction l with
  | nil => simp at mem
  | cons y l ih =>
    rw [search]
    rcases List.mem_cons.mp mem with rfl|h
    · simp [ok,check,good]
    · split
      · exact ⟨_,rfl⟩
      · exact ih h

theorem Done.choose {t : Book L ρ A d} (h : Done t x H S E)
    (width : (K:ℝ) ≤ (2:ℝ)^(κ ρ*x-E)) (work : vol x*H ≤ W)
    (products : vol x*(1+H*S) ≤ R) :
    ∃ p, t.choose (rows ρ x) (cols ρ x) K W R = some p := by
  obtain ⟨xs,mem,p,ok,c,w⟩ := h _ le_rfl
  have hp := p.pos
  have k := width.trans ((le_logb_iff_rpow_le (by norm_num) (by positivity)).mp w)
  exact t.find p xs ok ⟨Nat.cast_le.mp k,Nat.cast_le.mp (c.work.trans work),
    Nat.cast_le.mp (c.products.trans products)⟩ _ mem

end ThinMatmul.Cascade.Compile
