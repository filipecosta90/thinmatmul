import LiveReader

/-! The block entry floor and the interior window remainders are
charged to the same crop. No second asymptotic margin is needed.
All comparisons are integer comparisons after cross multiplication. -/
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
open PackedPool (entry crop)
variable {V F G R : ℕ} {T : Trace s n μ}

theorem entry_room (hn : 513 ≤ n) (hs : 0 < s)
    (slack : 2^(22*scale s n)*R ≤ V) (pos : 0 < R) :
    n^91 * R < V := by
  have h := scale_lower hn hs
  have e : n^91 < 2^(22*scale s n) := by
    refine (Nat.pow_le_pow_left (ell_lower n) _).trans_lt ?_
    rw [← pow_mul]
    have := Population.ell_pos n
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  exact (Nat.mul_lt_mul_of_pos_right e pos).trans_le slack

def entryAccount (hn : 513 ≤ n) (room : n^91*R < V) (pos : 0 < R) : Retention n where
  initial := V
  kept := entry V R
  roots := 1
  pos := Nat.zero_lt_of_lt room
  less := (PackedPool.entry_exact V pos).1
  loss := by
    obtain ⟨_,h,_⟩ := PackedPool.entry_exact V pos
    have e : V-entry V R ≤ R := by omega
    have first : 0 < n := by omega
    exact (Nat.mul_le_mul_left _ e).trans
      (room.le.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos Nat.one_pos (Nat.pow_pos first))))

theorem ratio (hn : 513 ≤ n) (a : Retention n)
    (small : a.roots ≤ 8*n^6) :
    n^74 * (a.initial - a.kept) ≤ a.initial := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n^91 from Nat.pow_pos (by omega))
  have e : n^74*(a.roots*n^10) ≤ n^91 := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ small)).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (show 8 ≤ n by omega)))).trans ?_
    exact le_of_eq (by ring)
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul_left (n^74) a.loss).trans (by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ e)

theorem retain (hn : 513 ≤ n) (a : Retention n)
    (small : a.roots ≤ 8*n^6) :
    (n^50-1)*a.initial ≤ n^50*a.kept := by
  have e : n^50 * (a.initial-a.kept) ≤ a.initial :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 0 < n)
      (by decide : 50 ≤ 74))).trans (ratio hn a small)
  rw [Nat.mul_sub] at e
  rw [Nat.sub_mul,one_mul]
  omega

theorem cropped (hn : 513 ≤ n) (room : n^91*R < V)
    (pos : 0 < R) (hf : 0 < F) (G : ℕ)
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    crop (n^50) V F G * F * a.initial ≤ entry V R * G * a.kept := by
  let c := (entryAccount hn room pos).product a
  have bound : c.roots ≤ 8*n^6 := by
    change 1+a.roots ≤ _
    have h : 0 < n^6 := Nat.pow_pos (by omega)
    omega
  have hold : (n^50-1)*(V*a.initial) ≤ n^50*(entry V R*a.kept) := retain hn c bound
  have posN : 0 < n^50 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ posN
  calc
    _ = (n^50*F*crop (n^50) V F G)*a.initial := by ac_rfl
    _ ≤ ((n^50-1)*(V*G))*a.initial :=
      Nat.mul_le_mul_right _ (PackedPool.crop_floor posN hf V G).1
    _ = ((n^50-1)*(V*a.initial))*G := by ac_rfl
    _ ≤ (n^50*(entry V R*a.kept))*G := Nat.mul_le_mul_right _ hold
    _ = _ := by ac_rfl

theorem block_crop [Fact (μ^2 ≤ n)] (hn : 513 ≤ n) (hs : 0 < s) (group : bands ∈ mesh n)
    (align : ZeroTilt.Aligned T bands t)
    (cut : t.blocks = before ++ jobs :: after) (i : Fin 3)
    (pos : 0 < R) (size : R ≤ footprint s n (piece n bands before.length))
    (a : Retention n) (small : a.roots ≤ 7*n^6) :
    let V := dots n s before
    let F := PackedPool.input (PackedBranch.events jobs i)
    let G := PackedPool.output (PackedBranch.events jobs i)
    n^91 * R < V i ∧
    PackedBranch.returned jobs (n^50) V i * F * a.initial ≤ entry (V i) R * G * a.kept := by
  have big := (block hn hs group align cut i).2.2.2
  have room := entry_room hn hs ((Nat.mul_le_mul_left _ size).trans big) pos
  exact ⟨room,cropped hn room pos
    (PackedPool.positive (PackedBranch.events_spec jobs i).1).1 _ a small⟩

end
end ThinMatmul.LiveCap
