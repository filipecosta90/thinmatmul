import LiveProduct

/-! The unused quotient at block entry may absorb the last integer
rounding of the shared factor. Pool it before the division so that
the same proof covers a partial or empty final window. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section
variable {μ : ℕ} {plain : Bool}

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}
open ReaderPolicy (Retention)
open PackedPool (entry input output crop)
variable {V F G R : ℕ} {T : Trace s n μ}

/-- The integral number of surviving copies of the output digit
product, after discarding entry and internal rounding remainders. -/
def copies (V R F : ℕ) (a : Retention n) :=
  (V/R * (R/F)) * a.kept / a.initial

theorem floor_account (hn : 513 ≤ n) (room : n^91*R < V)
    (pos : 0 < R) (dv : F ∣ R)
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    (n^50 - 1)*V ≤ n^50 * (copies V R F a * F) := by
  let c := (entryAccount hn room pos).product a
  have hb : c.roots ≤ 8*n^6 := by
    change 1+a.roots ≤ _
    have h : 0 < n^6 := Nat.pow_pos (by omega)
    omega
  have large : 2*n^50 ≤ n^74 := by
    rw [show 74 = 1+50+23 by decide,pow_add,pow_add,pow_one]
    exact (Nat.mul_le_mul_right _ (show 2 ≤ n by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  have h₁ : 2*n^50*(V*a.initial - entry V R*a.kept) ≤ V*a.initial :=
    (Nat.mul_le_mul_right _ large).trans (ratio hn c hb)
  have h₂ : 2*n^50 * (F*a.initial) ≤ V*a.initial := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul
      (large.trans (Nat.pow_le_pow_right (by omega) (by decide : 74 ≤ 91)))
      (Nat.le_of_dvd pos dv)).trans room.le)
  have h₃ : entry V R*a.kept ≤ (copies V R F a * F)*a.initial + F*a.initial := by
    have eq : entry V R*a.kept = F*(V/R*(R/F)*a.kept) := by
      calc
        _ = V/R*(R/F*F)*a.kept := by rw [Nat.div_mul_cancel dv]; rfl
        _ = _ := by ac_rfl
    have lo := (PackedPool.entry_exact (V/R*(R/F)*a.kept) a.pos).2.1
    rw [eq]
    refine (Nat.mul_le_mul_left F lo.le).trans ?_
    rw [Nat.mul_add,entry]
    unfold copies
    exact le_of_eq (by ac_rfl)
  have h₄ : V*a.initial - (copies V R F a * F)*a.initial ≤
      (V*a.initial - entry V R*a.kept) + F*a.initial := by omega
  have h₅ : 2*n^50*(V*a.initial - (copies V R F a * F)*a.initial) ≤
      V*a.initial + V*a.initial := (Nat.mul_le_mul_left (2*n^50) h₄).trans
    (by rw [Nat.mul_add]; exact Nat.add_le_add h₁ h₂)
  rw [Nat.mul_sub,Nat.mul_assoc 2,Nat.mul_assoc 2] at h₅
  apply Nat.le_of_mul_le_mul_right _ a.pos
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,Nat.mul_assoc,Nat.mul_assoc]
  omega

theorem floor_crop (hn : 513 ≤ n) (room : n^91*R < V)
    (pos : 0 < R) (hf : 0 < F) (dv : F ∣ R) (G : ℕ)
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    crop (n^50) V F G ≤ copies V R F a * G := by
  have h : 0 < n^50 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos h hf)
  refine (PackedPool.crop_floor h hf V G).1.trans ?_
  rw [← Nat.mul_assoc (n^50-1)]
  exact (Nat.mul_le_mul_right G (floor_account hn room pos dv a small)).trans
    (le_of_eq (by ac_rfl))

/-- The actual chronological cut, on every one of its three dots.
The reservation R can be any multiple of the input digit product
up to the full product of all split alphabets and shared indices. -/
theorem return_fits [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3)
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    let b := piece n bands before.length
    let V := dots n s before
    let F := input (PackedBranch.events jobs i)
    let G := output (PackedBranch.events jobs i)
    F ∣ footprint s n b ∧
      ∀ R, F ∣ R → 0 < R → R ≤ footprint s n b →
        n^91*R < V i ∧ PackedBranch.returned jobs (n^50) V i ≤ copies (V i) R F a * G := by
  dsimp only
  refine ⟨dvd_mul_of_dvd_left (divides hn align cut i) _,?_⟩
  intro R dv pos size
  have room := (block_crop hn hs group align cut i pos size a small).1
  exact ⟨room,floor_crop hn room pos
    (PackedPool.positive (PackedBranch.events_spec jobs i).1).1 dv _ a small⟩

theorem whole [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3)
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    let R := footprint s n (piece n bands before.length)
    let V := dots n s before
    let F := input (PackedBranch.events jobs i)
    let G := output (PackedBranch.events jobs i)
    F ∣ R ∧ n^91*R < V i ∧ PackedBranch.returned jobs (n^50) V i ≤ copies (V i) R F a * G := by
  have h := return_fits hn hs group align cut i a small
  exact ⟨h.1,h.2 _ h.1 (volume_pos hn _ _ _) le_rfl⟩

end
end ThinMatmul.LiveCap
