import LiveReserve

/-! Actual width of both classes on all reserved move digits. We
also count two shared indices at every root in every window, even
for inactive roots and for the last incomplete window. -/
namespace ThinMatmul.LiveCap
open Population (ell r ell_lower level_ell)
open ThinMatmul.Dyadic (level)
open SingleRun (Trace mesh)
open PackedBranch (Job Shapes Dots Layouts Pools finalDots loan pools)
open PackedFourier (Ticket)
open BlockVariance (Move blockMoves tuples parts)
noncomputable section

variable {n s : ℕ} {bands pre rest : List ℕ}
  {before after : List (List Job)} {jobs : List Job} {t : Ticket}

def shared (s n : ℕ) (bands : List ℕ) :=
  (n^92)^(2*s*(parts (ell n) bands).length)

def volume (s n : ℕ) (bands : List ℕ) (ms : List Move) :=
  (tuples ms).size * shared s n bands

def footprint (s n : ℕ) (bands : List ℕ) :=
  volume s n bands (blockMoves s (level n) bands)

theorem upper_move (m : Move) (h : m ∈ blockMoves s (level n) bands) : m.n+1 ≤ 2*r n := by
  obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp hit
  obtain ⟨lo,hi,e⟩ := Dyadic.band_range hq
  have hv : q.Valid := ⟨by have := Dyadic.visits_pos b (level n); omega,
    by rw [e]; exact Dyadic.stride_pos ..⟩
  rw [BlockVariance.pair_coordinates q hv m hm]
  have : Dyadic.visits b (level n) ≤ r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  omega

theorem one (m : Move) (h : m.n+1 ≤ 2*r n) :
    ReaderSwap.mass m.second m.n ≤ 2^(2*level n+3) := by
  have hp : ReaderSwap.p m.second m.n ≤ 2^(level n+2) := by
    rw [ReaderSwap.p,pow_add]
    have := ReaderSwap.rows m.second m.n
    unfold r at h
    omega
  have hu : m.n+1 ≤ 2^(level n+1) := by rw [pow_succ']; exact h
  rw [show 2*level n+3 = level n+2+(level n+1) by omega,pow_add]
  exact Nat.mul_le_mul hp hu

theorem tuple_size (ms : List Move) (small : ∀ m ∈ ms, m.n+1 ≤ 2*r n) :
    (tuples ms).size ≤ 2^((2*level n+3)*ms.length) := by
  induction ms with
  | nil => exact le_of_eq (by simp [BlockVariance.tuples_size])
  | cons m ms ih =>
    change (m.rows.pair (tuples ms)).size ≤ _
    rw [Schedule.size_pair,m.rows_size,List.length_cons,Nat.mul_succ,
      Nat.add_comm (_*_),pow_add]
    exact Nat.mul_le_mul (one m (small _ List.mem_cons_self))
      (ih (fun x hx => small _ (List.mem_cons_of_mem _ hx)))

theorem tuple_pos (ms : List Move) : 0 < (tuples ms).size := by
  induction ms with
  | nil => exact Nat.one_pos
  | cons m ms ih =>
    change 0 < (m.rows.pair (tuples ms)).size
    rw [Schedule.size_pair,m.rows_size]
    exact Nat.mul_pos (ReaderSwap.mass_pos (Nat.succ_pos _)) ih

theorem volume_pos (hn : 513 ≤ n) (s : ℕ) (bands : List ℕ) (ms : List Move) :
    0 < volume s n bands ms := Nat.mul_pos (tuple_pos _)
      (Nat.pow_pos (Nat.pow_pos (by omega)))

def margin (n : ℕ) := if ell n = 10 then 8 else 6

theorem accounting (hn : 513 ≤ n) :
    4*(2*level n+3)*r n + margin n*r n ≤ 6*r n*ell n ∧
    184*(ell n+1) ≤ margin n*r n*ell n := by
  obtain ⟨he,hr,hl⟩ := large hn
  by_cases h : ell n = 10
  · have hlo := (level_ell n).2
    have : level n = 5 := by omega
    rw [margin,ite_eq_left h,h,this]
    omega
  · rw [margin,ite_eq_right h]
    have fit : 4*(2*level n+3)+6 ≤ 6*ell n := by omega
    constructor
    · rw [← Nat.add_mul,Nat.mul_right_comm 6]
      exact Nat.mul_le_mul_right _ fit
    · have high : 64 ≤ r n :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ level n by
          have := (level_ell n).2; omega)
      exact (show 184*(ell n+1) ≤ 6*64*ell n by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ high))

theorem volume_size (hn : 513 ≤ n) {ms : List Move}
    (small : ∀ m ∈ ms, m.n+1 ≤ 2*r n)
    (len : ms.length ≤ 4*s*r n*ell n^2) (short : bands.length ≤ ell n^2) :
    volume s n bands ms ≤ 2^(6*scale s n) := by
  have wind := (BlockVariance.parts_count (Population.ell_pos n) bands).trans
    (Nat.add_le_add_right short _)
  have he := (Nat.pow_le_pow_left (ell_lower n) 92)
  have f := Nat.mul_le_mul (tuple_size ms small)
    (Nat.pow_le_pow_left he (2*s*(parts (ell n) bands).length))
  rw [← pow_mul 2 (ell n) 92,← pow_mul 2 (ell n*92),← pow_add] at f
  refine f.trans (Nat.pow_le_pow_right (by decide) ?_)
  have h₁ := Nat.mul_le_mul_left (2*level n+3) len
  have h₂ := Nat.mul_le_mul_left (184*s) wind
  have a : 4*(2*level n+3)*r n + margin n*r n ≤ 6*r n*ell n := (accounting hn).1
  have b : 184*(ell n+1) ≤ margin n*r n*ell n := (accounting hn).2
  calc
    _ = (2*level n+3)*ms.length + 184*s*((parts (ell n) bands).length*ell n) := by ring
    _ ≤ (2*level n+3)*(4*s*r n*ell n^2)+184*s*(ell n^2+ell n) := Nat.add_le_add h₁ h₂
    _ = (4*(2*level n+3)*r n)*(s*ell n^2) + 184*(ell n+1)*(s*ell n) := by ring
    _ ≤ (4*(2*level n+3)*r n)*(s*ell n^2) + (margin n*r n*ell n)*(s*ell n) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _
    _ = (4*(2*level n+3)*r n + margin n*r n)*(s*ell n^2) := by ring
    _ ≤ 6*r n*ell n*(s*ell n^2) := Nat.mul_le_mul_right _ a
    _ = 6*scale s n := by unfold scale; ring

theorem footprint_size (hn : 513 ≤ n) (s : ℕ) (short : bands.length ≤ ell n^2) :
    footprint s n bands ≤ 2^(6 * scale s n) :=
  volume_size hn (fun m hm => upper_move m hm)
    ((BlockVariance.block_size s (level n) bands).trans (Nat.mul_le_mul_left _ short)) short

end
end ThinMatmul.LiveCap
