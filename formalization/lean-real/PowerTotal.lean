import RamWireFreezeScript
import PowerRoute

/-! A single exponent covers the arithmetic work and the register
archive of every candidate at every admitted seed size.
Each comparison of two unencoded source names is counted once. -/
namespace ThinMatmul.Cascade.Compile.Guarded
open WordRAM.Flat (extract)
variable {a b N n i j C L D : ℕ}

def trialCharge (a b : ℕ) (t : Runtime 3) (xs : List Entry) :=
  match t a b xs with
  | none => 0
  | some p => p.plan.emit.P.work + inspected (extract p.plan) + WordRAM.Flat.Freeze.fee p.plan 1

def measuredWork (M : Menu n i j C L) (a b : ℕ) :=
  (M.routines.map fun t => ((trials [n,i,j] (a*b)).map (trialCharge a b t)).sum).sum

theorem per_trial (D : ℕ) : ∃ r : ℕ, ∀ {a b n i j : ℕ} (t : Runtime 3),
    0 < a → 0 < b → Safe D [n,i,j] t → ∀ xs ∈ trials [n,i,j] (a*b),
    trialCharge a b t xs ≤ (a*b+2)^r := by
  have e := (Poly.constant 8).mul Poly.linear
  have w : Poly (fun N => envelope D (8*N) 3) :=
    (((Poly.constant _).mul ((e.power _).power _)).power _).mul ((Poly.constant _).mul (e.mul e))
  obtain ⟨k,m⟩ := disk_poly D 3 e
  obtain ⟨s,p⟩ := archive_price 3 k
  have disk := (Poly.linear.add (Poly.constant 2)).power k
  have raw := (Poly.constant 3).mul ((Poly.constant (4096*(1+1))).mul
    ((disk.add (Poly.constant 1)).power 2))
  obtain ⟨r,h⟩ := (w.add ((Poly.linear.add (Poly.constant 2)).power s)).add raw
  refine ⟨r,?_⟩
  intro a b n i j t ha hb safe xs hx
  unfold trialCharge
  split
  · exact Nat.zero_le _
  · next out eq =>
    have big : a*b ≤ 8*(a*b) := Nat.le_mul_of_pos_left _ (by decide)
    obtain ⟨f,g⟩ := safe (N:=8*(a*b)) hx le_rfl ((Nat.le_mul_of_pos_right _ hb).trans big)
      ((Nat.le_mul_of_pos_left _ ha).trans big) eq
    have cap := g.trans (m (a*b))
    exact (Nat.add_le_add (Nat.add_le_add f (p _ cap))
      (WordRAM.Flat.Freeze.fee_le _ 1 _ cap)).trans (h (a*b))

theorem all_trials (L C : ℕ) : ∃ k : ℕ, ∀ {a b n i j : ℕ} (M : Menu n i j C L),
    0 < a → 0 < b → measuredWork M a b ≤ M.routines.length * (a*b+2)^k := by
  obtain ⟨D,h⟩ := safe_all L C
  obtain ⟨r,bill⟩ := per_trial D
  obtain ⟨k,p⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 1)).power 15).mul
    ((Poly.linear.add (Poly.constant 2)).power r)
  refine ⟨k,?_⟩
  intro a b n i j M ha hb
  apply sum_bounded
  intro t ht
  exact (sum_bounded _ _ (bill t ha hb (h M _ ht))).trans
    ((Nat.mul_le_mul_right _ (trials_three n i j a b)).trans (p (a*b)))

theorem uniform_area (L C : ℕ) : ∃ k : ℕ, ∀ (M : Machine) (a b : ℕ), M.L = L → M.J = C →
    0 < a → 0 < b → M.n ≤ 8*(a*b) → M.mid ≤ 8*(a*b) → M.bot ≤ 8*(a*b) →
    measuredWork M.table a b ≤ (a*b+2)^k := by
  obtain ⟨r,h⟩ := all_trials L C
  have e := ((Poly.constant 8).mul Poly.linear).add (Poly.constant 1)
  obtain ⟨k,p⟩ := (e.mul (e.mul e)).mul ((Poly.linear.add (Poly.constant 2)).power r)
  refine ⟨k,?_⟩
  intro M a b hL hC ha hb hn hi hj
  subst L C
  have len := M.count.trans (Nat.mul_le_mul (Nat.succ_le_succ hn)
    (Nat.mul_le_mul (Nat.succ_le_succ hi) (Nat.succ_le_succ hj)))
  exact (h M.table ha hb).trans ((Nat.mul_le_mul_right _ len).trans (p (a*b)))

end ThinMatmul.Cascade.Compile.Guarded
