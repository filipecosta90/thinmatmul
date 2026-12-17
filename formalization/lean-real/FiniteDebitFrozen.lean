import FiniteDebitScan

/-! Freeze the books and the station order before any input dimensions
or budgets are known. Search the frozen list by the metered scan. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000
namespace ThinMatmul.Cascade.Compile
open BudgetTransfer ShortListScale
variable {n n₁ n₂ C L d : ℕ}

namespace Meter

/-- The slot tables are arguments of this function, outside its loop. -/
def fromBook {ρ : ℝ} (A : ℝ) (e : A = catalogCost L C)
    (book : Flat.Book n) (h : book.Valid C L ρ) (t : Run d) : Run (d+1) :=
  fun a b xs => match xs with
  | [] => (none,0)
  | (q,u,v,i,j)::rest =>
    if large : Φ n ≤ q then
      let r : Realized n q L ρ A × ℕ := e.symm ▸ book.priced h q large
      if good : q ≤ u*v ∧ 0<u ∧ 0<v ∧ 0 < i ∧ 0 < j ∧ a ≤ i*r.1.F.x*u ∧ b ≤ j*r.1.F.y*v then
        let tail := t i j rest
        (tail.1.map (fun f => f.append r.1 a b u v good),r.2 + tail.2)
      else (none,r.2)
    else (none,0)

def freeze (M : Menu n n₁ n₂ C L) (p : Triple n n₁ n₂ C L) : Run 3 :=
  fromBook M.cap M.price (Flat.flatten p.1.cat) (Flat.flatten_valid p.1.cat)
    (fromBook M.cap M.price (Flat.flatten p.2.1.cat) (Flat.flatten_valid p.2.1.cat)
      (fromBook M.cap M.price (Flat.flatten p.2.2.cat) (Flat.flatten_valid p.2.2.cat) stop))

theorem freeze_eq (M : Menu n n₁ n₂ C L) (p : Triple n n₁ n₂ C L) :
    freeze M p = triple M p := rfl

def start (a b K W R : ℕ) : List (Run 3) → Option (Answer a b 3 K W R) × ℕ
  | [] => (none,0)
  | t::ts =>
    let r := searchPaid t a b K W R (trials 3 (a*b))
    match r.1 with
    | some ans => (some ans,r.2)
    | none =>
      let tail := start a b K W R ts
      (tail.1,r.2 + tail.2)

theorem start_eq (M : Menu n n₁ n₂ C L) (a b K W R : ℕ) (ps : List (Triple n n₁ n₂ C L)) :
    start a b K W R (ps.map (freeze M)) = scanPaid M a b K W R ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons,start,scanPaid,freeze_eq,ih]
    cases (searchPaid (triple M p) a b K W R (trials 3 (a*b))).1 <;> rfl

end Meter

namespace Machine
variable (M : Machine)

def frozen : List (Meter.Run 3) := M.table.stations.map (Meter.freeze M.table)

theorem frozen_eq (a b K W R : ℕ) :
    Meter.start a b K W R M.frozen = M.paid a b K W R :=
  Meter.start_eq _ _ _ _ _ _ _

theorem frozen_budget : ∃ k : ℕ, ∀ a b K W R,
    let r := Meter.start a b K W R M.frozen
    r.1 = M.execute a b K W R ∧ r.2 ≤ (a*b+2)^k := by
  obtain ⟨k,h⟩ := M.paid_poly
  refine ⟨k,?_⟩
  intro a b K W R
  rw [M.frozen_eq]
  exact ⟨M.paid_eq ..,h ..⟩

end Machine
end ThinMatmul.Cascade.Compile
