import ThinMatmul.PackedDigitRounding
import ThinMatmul.PackedDigitCopies

/-!
Lemma E.3, including the modular test and the exact number of surviving
terms. The base may be any integer ≥ 2. No power-of-two assumption
is needed. The length bound is independent of the packed suffix lengths.
-/
namespace ThinMatmul.PackedDigit
variable {B : Int}

def near (B s : Int) : Bool :=
  decide (s % B^5 ≤ B ∨ B^5 ≤ s % B^5 + B)

def residueTest (B : Int) (r : Triple) : Bool := near B (r.1+r.2.1+r.2.2)

def schedule (B : Int) := copies 0 (B.toNat^5) (residueTest B)

def residues (B : Int) (l : List Digit) : Triple :=
  ((l.map (xLeg B)).sum % B^5, (l.map (yLeg B)).sum % B^5, (l.map (zLeg B)).sum % B^5)

theorem schedule_length (B : Int) : (schedule B).length ≤ B.toNat^15 := by
  rw [show (15:Nat) = 5*3 by decide, Nat.pow_mul]
  exact copies_length _ _ _

theorem mod_triple (x y z m : Int) :
    (x%m+y%m+z%m)%m = (x+y+z)%m := by
  rw [Int.add_emod_emod, ← Int.emod_add_emod (x%m+y%m) m z, ← Int.add_emod,
    Int.emod_add_emod]

theorem combined (B : Int) (l : List Digit) :
    residueTest B (residues B l) = near B (total B l) := by
  apply Bool.eq_iff_iff.mpr
  unfold residueTest residues near total
  rw [decide_eq_true_eq, decide_eq_true_eq]
  simp only [mod_triple]

theorem schedule_count (hb : 2 ≤ B) (l : List Digit) :
    (schedule B).count (residues B l) = if near B (total B l) then 1 else 0 := by
  have h (x : Int) : 0 ≤ x % B^5 ∧ x % B^5 < 0 + (↑(B.toNat^5) : Int) := by
    rw [Int.zero_add, Int.natCast_pow, Int.ofNat_toNat, Int.max_eq_left (by omega)]
    have p : 0 < B^5 := Int.pow_pos (by omega)
    exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ p⟩
  rw [← combined]
  exact copies_count (residueTest B) (h _) (h _) (h _)

theorem near_match (hb : 2 ≤ B) {s : Int} (hs : -B ≤ s) (hs' : s ≤ 0) : near B s = true := by
  have ht : B < B^5 := by
    simpa only [Int.pow_one] using (Int.pow_lt_pow_of_lt (a:=B) (by omega) (show 1 < 5 by decide))
  simp only [near, decide_eq_true_eq]
  by_cases h : s = 0
  · rw [h, Int.zero_emod]; omega
  have he : s % B^5 = s+B^5 :=
    ((Int.ediv_emod_unique (q:=-1) (b:=B^5) (by omega)).mpr
      ⟨by rw [Int.mul_neg, Int.mul_one]; omega, by omega, by omega⟩).2
  omega

theorem near_miss (hb : 2 ≤ B) {j s : Int} (hj : 6*j < B)
    (hs : 2*B-3*j ≤ s) (hs' : s ≤ j*B^4) : near B s = false := by
  have hb' : B < B^4 := by
    simpa only [Int.pow_one] using (Int.pow_lt_pow_of_lt (a:=B) (by omega) (show 1 < 4 by decide))
  have gap : s+B < B^5 := by
    have h := Int.mul_le_mul_of_nonneg_right (show j+1 ≤ B by omega)
      (show 0 ≤ B^4 by omega)
    rw [Int.add_mul, Int.one_mul, Int.mul_comm B] at h
    rw [Int.pow_succ]
    omega
  simp only [near, Int.emod_eq_of_lt (show 0 ≤ s by omega) (show s < B^5 by omega)]
  simp [show ¬s ≤ B by omega, show ¬B^5 ≤ s+B by omega]

theorem accepted_iff (hb : 2 ≤ B) (l : List Digit) (hj : 6*(l.length:Int) < B)
    (hl : ∀ a ∈ l, Valid B a) : near B (total B l) = true ↔ ∀ a ∈ l, a.v = a.h := by
  rcases total_bounds hb l hl with ⟨eq,lo,hi⟩|⟨⟨a,ha,ne⟩,lo,hi⟩
  · exact ⟨fun _ => eq, fun _ => near_match hb (by omega) hi⟩
  · rw [near_miss hb hj lo hi]
    exact ⟨fun h => by contradiction, fun h => (ne (h a ha)).elim⟩

/-- Lemma E.3. Each copy restricts each leg to its own residue.
Counting the common triple therefore counts the surviving copies. -/
theorem testing_packed_digits (hb : 2 ≤ B) :
    (schedule B).length ≤ B.toNat^15 ∧
    ∀ l : List Digit, 6*(l.length:Int) < B → (∀ a ∈ l, Valid B a) →
      (schedule B).count (residues B l) = if l.all (fun a => decide (a.v = a.h)) then 1 else 0 := by
  refine ⟨schedule_length B, ?_⟩
  intro l hj hl
  have eq : near B (total B l) = l.all (fun a => decide (a.v = a.h)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq, accepted_iff hb l hj hl]
  rw [schedule_count hb, eq]

end ThinMatmul.PackedDigit
