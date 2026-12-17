import RationalStopVisits

/-! An explicit polynomial charge for the score arithmetic, generating
all cache names, and all repeated stop queries by the backward expansion.
A table inspection compares a key of length at most t. We count one full
linear search even when the first key matches. The base score table is
fixed. Coefficient arithmetic and the rest of the circuit constructor
are not charged by this estimate. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower WeightedRows
universe u
variable {S : Type}

def cacheReads (s : Schedule S) (t : ℕ) (T : List (Record S)) :=
  (T.map fun p => (List.range' p.lo (p.hi+1-p.lo)).length *
    ((words s.entries t).length * (p.yes.length + p.no.length))).sum

def lookupCost (T : List (Record S)) := 2*T.length + inspections T

variable (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ))
  (large : 2 ≤ s.size)

include large in
theorem cache_reads :
    cacheReads s t (records s t γ n bs) ≤ 2*WindowPower.visits bs*(s.size^t)^4 := by
  have h : t+1 ≤ s.size^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left large _)
  have e := key_count s t (show 0 < s.size by omega)
  have k := e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  have y : s.size^t * ((keys s t).length+(keys s t).length) ≤ 2*(s.size^t)^4 :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add k k)).trans_eq (by ring)
  induction bs with
  | nil => simp [cacheReads,records,book,WindowPower.visits]
  | cons a bs ih =>
    rw [show records s t γ n (a::bs) =
      prepare s t (panel s γ n a) :: records s t γ n bs from rfl]
    have head := Nat.mul_le_mul_left a.duration y
    rw [cacheReads,List.map_cons,List.sum_cons]
    refine le_trans (Nat.add_le_add (show _ ≤ a.duration*(2*(s.size^t)^4) from ?_) ih) ?_
    swap
    · rw [show WindowPower.visits (a::bs) = a.duration + WindowPower.visits bs from rfl]
      exact le_of_eq (by ring)
    simpa only [prepare,panel,List.length_range',ScanCircuit.words_length,Band.duration,
      table,List.length_map,Schedule.size] using head

include large in
theorem query (ps : List (Panel S)) :
    lookupCost (book s t ps) ≤ 4*ps.length*(s.size^t)^3 := by
  have h := book_bound s ps large t
  have p := Nat.one_le_pow t s.size (show 0 < s.size by omega)
  have u : 2*ps.length ≤ 2*ps.length*(s.size^t)^3 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  rw [lookupCost,show (book s t ps).length = ps.length from List.length_map _]
  linarith

variable {K : Type u} [Lean.Grind.CommRing K] {I x y k r P : ℕ}

def bill (D : StoppedList.Data K (Tuple S t) I x y k r t P) (depth : ℕ) :=
  let T := records s t γ n bs
  ((T.map fun p => ops p.yes + ops p.no).sum + cacheReads s t T) +
    ((expanded D depth).map Prod.snd).sum * lookupCost T

def constant (bs : List (Band S ℚ)) (depth : ℕ) :=
  4*bs.length + 2*WindowPower.visits bs + 4*bs.length*2^depth

include large in
theorem fixed (D : StoppedList.Data K (Tuple S t) I x y k r t P) (depth : ℕ) :
    bill s t γ n bs D depth ≤ constant bs depth * (r+1)*(s.size^t)^(P*depth+4) := by
  let U := s.size^t
  have p : 1 ≤ U := Nat.one_le_pow t s.size (by omega)
  have startup : ((records s t γ n bs).map fun p => ops p.yes + ops p.no).sum ≤
      4*bs.length*U^4 := by
    rw [records,book_ops]
    simpa only [List.length_map] using polynomial s t (bs.map (panel s γ n)) large
  have step : lookupCost (records s t γ n bs) ≤ 4*bs.length*U^3 := by
    simpa only [records,List.length_map] using query s t large (bs.map (panel s γ n))
  have count : ((expanded D depth).map Prod.snd).sum ≤ r*(2^depth*U^(P*depth)) := by
    have h := seeds D.plan s large ((List.finRange r).map D.slot) depth
    simpa only [expanded,List.map_map,Function.comp_def,List.length_map,List.length_finRange] using h
  have a : U^4 ≤ (r+1)*U^(P*depth+4) := (Nat.pow_le_pow_right p
    (show 4 ≤ P*depth+4 by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have b : r*U^(P*depth+3) ≤ (r+1)*U^(P*depth+4) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right p (by omega))
  have h₁ := Nat.mul_le_mul_left (4*bs.length+2*WindowPower.visits bs) a
  have h₂ := Nat.mul_le_mul_left (4*bs.length*2^depth) b
  apply le_trans (Nat.add_le_add (Nat.add_le_add startup (cache_reads s t γ n bs large))
    (Nat.mul_le_mul count step))
  unfold constant
  dsimp only [U] at h₁ h₂ ⊢
  rw [pow_add (s.size^t) (P*depth) 3] at h₂
  linarith only [h₁,h₂]

end ThinMatmul.RationalStop.Integer
