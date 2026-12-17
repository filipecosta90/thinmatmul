import FiniteDebitRun

/-! A metered version of the actual rectangular search, including
the rejected trials and all stations visited before a success. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace ThinMatmul.Cascade.Compile
variable {n n₁ n₂ C L : ℕ}

namespace Meter
variable (M : Menu n n₁ n₂ C L) (a b K W R : ℕ)

def scanPaid : List (Triple n n₁ n₂ C L) → Option (Answer a b 3 K W R) × ℕ
  | [] => (none,0)
  | p::ps =>
    let r := searchPaid (triple M p) a b K W R (trials 3 (a*b))
    match r.1 with
    | some ans => (some ans,r.2)
    | none =>
      let tail := scanPaid ps
      (tail.1,r.2 + tail.2)

theorem scan_eq (ps : List (Triple n n₁ n₂ C L)) :
    (scanPaid M a b K W R ps).1 = scan a b K W R (ps.map (trialList M)) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [scanPaid,List.map_cons,scan,← ih]
    have eq := search_eq (triple M p) a b K W R (trials 3 (a*b))
    rw [strip_triple] at eq
    simp only
    rw [← eq]
    cases (searchPaid (triple M p) a b K W R (trials 3 (a*b))).1 <;> rfl

theorem scan_bound (ps : List (Triple n n₁ n₂ C L)) :
    (scanPaid M a b K W R ps).2 ≤
      (ps.map fun p => ((trials 3 (a*b)).map (Triple.lookup p)).sum).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have bill := search_bound M p a b K W R (trials 3 (a*b)) (fun _ h => h)
    rw [scanPaid,List.map_cons,List.sum_cons]
    simp only
    split
    · exact bill.trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add bill ih

theorem stations : M.stations.map (trialList M) = M.routines := by
  simp only [Menu.stations,Menu.routines,cross,List.map_flatMap,List.map_map,
    Function.comp_def,trialList]

end Meter

namespace Machine
variable (M : Machine) (a b K W R : ℕ)

def paid := Meter.scanPaid M.table a b K W R M.table.stations

theorem paid_eq : (M.paid a b K W R).1 = M.execute a b K W R := by
  rw [paid,Meter.scan_eq,Meter.stations]
  rfl

theorem paid_bound : (M.paid a b K W R).2 ≤ M.lookupCost (a*b) :=
  Meter.scan_bound M.table a b K W R _

theorem paid_poly : ∃ k : ℕ, ∀ a b K W R, (M.paid a b K W R).2 ≤ (a*b+2)^k := by
  obtain ⟨k,h⟩ := M.lookup_poly
  exact ⟨k,fun a b K W R => (M.paid_bound a b K W R).trans (h _)⟩

end Machine
end ThinMatmul.Cascade.Compile
