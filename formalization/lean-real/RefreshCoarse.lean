import RefreshCost
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}
variable {B : List (List ℝ)} {u : List Flag} {L : List ℝ}

def skim : List (List ℝ) → Path → List Flag
  | [],_ => []
  | x::B,w => lastFlag (w.take x.length) :: skim B (w.drop x.length)

def priceList (k : ℕ) (Z : Fin 3 → ℝ) (u : List Flag) := (u.map (price k Z)).prod

theorem ready_left (ht : Ready (ts++us)) : Ready ts := fun x e =>
  ht x (List.mem_append_left _ e)
theorem ready_right (ht : Ready (ts++us)) : Ready us := fun x e =>
  ht x (List.mem_append_right _ e)

theorem read_cell {f : Flag} (Z : Fin 3 → ℝ) (ts us : List ℝ) (B : List (List ℝ))
    (u : List Flag) :
    expect Z (ts++us) (fun w => flag (skim (ts::B) w=f::u)) =
      expect Z ts (fun w => flag (lastFlag w=f)) *
        expect Z us (fun w => flag (skim B w=u)) := by
  rw [expect_append, mul_comm, ← expect_mul]
  apply expect_eq
  intro w e
  rw [mul_comm,← expect_mul]
  apply expect_eq
  intro y _
  rw [skim,← e,List.take_left,List.drop_left]
  by_cases p : lastFlag w=f <;> by_cases q : skim B y=u <;> simp [flag,p,q]

theorem read_price (hk : 2 ≤ k) (hz : Valid Z) (ht : Ready (B.flatten++L))
    (cells : ∀ t ∈ B, cell k t) (len : u.length=B.length) :
    priceList k Z u ≤ expect Z (B.flatten++L) (fun w => flag (skim B w=u)) := by
  induction B generalizing u with
  | nil =>
    simp at len;subst u
    simp [skim,priceList,flag,expect_const hz]
  | cons t B ih =>
    cases u with
    | nil => simp at len
    | cons f u =>
      rw [List.flatten_cons,List.append_assoc] at ht ⊢
      rw [read_cell]
      have q := ih (ready_right ht) (fun x h => cells _ (List.mem_cons_of_mem _ h)) (Nat.succ.inj len)
      have pos : 0 ≤ priceList k Z u := by
        apply List.prod_nonneg
        intro x e
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
        exact price_nonneg hk hz _
      exact mul_le_mul (flag_price hk hz (ready_left ht) (cells t (by simp)) f) q pos
        (expect_flag_nonneg hz (ready_left ht) _)

end
end ThinMatmul.Border.Refresh
