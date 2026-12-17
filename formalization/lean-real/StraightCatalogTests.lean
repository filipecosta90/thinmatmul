import StraightCatalogSize
import RationalStopAlphabet

/-! Use a virtual base of size at least two in the *bounds*. No change
to any lookup table or word is needed for seeds with zero or one slots. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace ThinMatmul.BudgetTransfer.FixedTests
open WindowPower WeightedScan WeightedRows RationalStop.Integer
universe u
variable {S : Type}

def base (s : Schedule S) := max 2 s.size

theorem large (s : Schedule S) : 2 ≤ base s := le_max_left ..
theorem fits (s : Schedule S) : s.size ≤ base s := le_max_right ..
theorem pos (s : Schedule S) : 0 < base s := lt_of_lt_of_le (by decide : 0 < 2) (large s)

private theorem sum_le {X : Type} (l : List X) (f : X → ℕ) (k : ℕ)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a List.mem_cons_self)

theorem key_count (s : Schedule S) (t : ℕ) :
    (keys s t).length ≤ (t+1)^2*(base s)^t := by
  rw [RationalStop.Integer.keys,List.length_flatMap]
  apply le_trans (sum_le _ _ ((base s)^t*(t+1)) ?_)
  · rw [List.length_range]; exact le_of_eq (by ring)
  intro j hj
  have h := Nat.le_of_lt_succ (List.mem_range.mp hj)
  simp only [List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,ScanCircuit.words_length]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left (fits s) j).trans (Nat.pow_le_pow_right (pos s) h)) (Nat.succ_le_succ h)

theorem table_work (s : Schedule S) (t : ℕ) (a : Axis S) :
    ops (table s t a) ≤ 2*(t+1)^3*(base s)^t := by
  rw [ops,table,List.map_map]
  apply le_trans (sum_le _ _ (2*(t+1)) ?_)
  · exact (Nat.mul_le_mul_right _ (key_count s t)).trans_eq (by ring)
  intro z hz
  simp only [Function.comp_apply,probes]
  exact Nat.mul_le_mul_left 2 (Nat.succ_le_succ ((key_iff s t z.1 z.2).mp hz).1)

theorem scan_work (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :
    work s t ps ≤ 4*ps.length*(t+1)^3*(base s)^t := by
  rw [work,tables,List.map_map]
  apply le_trans (sum_le _ _ (2*(t+1)^3*(base s)^t + 2*(t+1)^3*(base s)^t) ?_)
  · exact le_of_eq (by ring)
  exact fun x _ => Nat.add_le_add (table_work s t (x.scores true))
    (table_work s t (x.scores false))

theorem polynomial (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :
    work s t ps ≤ 4*ps.length*((base s)^t)^4 := by
  have t' : t+1 ≤ (base s)^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left (large s) _)
  refine (scan_work s t ps).trans ?_
  rw [show ((base s)^t)^4 = ((base s)^t)^3 * (base s)^t by ring]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left t' 3))) (by rw [mul_assoc (4*ps.length)])

theorem book_bound (s : Schedule S) (ps : List (Panel S)) (t : ℕ) :
    inspections (book s t ps) ≤ 2*ps.length*((base s)^t)^3 := by
  have h : t+1 ≤ (base s)^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left (large s) _)
  have i := key_count s t
  have k := i.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  simp only [inspections,book,List.map_map,Function.comp_def,prepare,table,List.length_map,
    List.map_const',List.sum_replicate_nat]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add k k)).trans_eq (by ring)

variable (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ))

theorem cache_reads :
    cacheReads s t (records s t γ n bs) ≤ 2*WindowPower.visits bs*((base s)^t)^4 := by
  have h : t+1 ≤ (base s)^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left (large s) _)
  have e := key_count s t
  have k := e.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  have y : (base s)^t * ((keys s t).length+(keys s t).length) ≤ 2*((base s)^t)^4 :=
    (Nat.mul_le_mul_left _ (Nat.add_le_add k k)).trans_eq (by ring)
  induction bs with
  | nil => simp [cacheReads,records,book,WindowPower.visits]
  | cons a bs ih =>
    rw [show records s t γ n (a::bs) =
      prepare s t (panel s γ n a) :: records s t γ n bs from rfl]
    have head := Nat.mul_le_mul_left a.duration y
    rw [cacheReads,List.map_cons,List.sum_cons]
    refine le_trans (Nat.add_le_add (show _ ≤ a.duration*(2*((base s)^t)^4) from ?_) ih) ?_
    swap
    · rw [show WindowPower.visits (a::bs) = a.duration + WindowPower.visits bs from rfl]
      exact le_of_eq (by ring)
    simp only [prepare,panel,List.length_range',ScanCircuit.words_length,Band.duration,
      table,List.length_map]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (fits s) t))).trans head

theorem query (ps : List (Panel S)) :
    lookupCost (book s t ps) ≤ 4*ps.length*((base s)^t)^3 := by
  have h := book_bound s ps t
  have p := Nat.one_le_pow t (base s) (pos s)
  have u : 2*ps.length ≤ 2*ps.length*((base s)^t)^3 :=
    Nat.le_mul_of_pos_right _ (by positivity)
  rw [lookupCost,show (book s t ps).length = ps.length from List.length_map _]
  linarith

variable {K : Type u} [Lean.Grind.CommRing K] {I x y k r P : ℕ}

theorem fixed (D : StoppedList.Data K (Tuple S t) I x y k r t P) (depth : ℕ) :
    bill s t γ n bs D depth ≤ constant bs depth * (r+1)*((base s)^t)^(P*depth+4) := by
  let U := (base s)^t
  have p : 1 ≤ U := Nat.one_le_pow t (base s) (pos s)
  have startup : ((records s t γ n bs).map fun p => ops p.yes + ops p.no).sum ≤
      4*bs.length*U^4 := by
    rw [records,book_ops]
    simpa only [List.length_map] using polynomial s t (bs.map (panel s γ n))
  have step : lookupCost (records s t γ n bs) ≤ 4*bs.length*U^3 := by
    simpa only [records,List.length_map] using query s t (bs.map (panel s γ n))
  have count : ((expanded D depth).map Prod.snd).sum ≤ r*(2^depth*U^(P*depth)) := by
    have a : P+1 ≤ (base s)^P :=
      (Nat.lt_two_pow_self (n:=P)).trans_le (Nat.pow_le_pow_left (large s) P)
    have b : (P+1)^t ≤ U^P := by
      unfold U
      rw [← pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left a _
    have e : 1 ≤ (P+1)^t := Nat.one_le_pow t (P+1) (by omega)
    have u := Nat.pow_le_pow_left (show (P+1)^t+1 ≤ 2*U^P by omega) depth
    rw [mul_pow,← pow_mul] at u
    simp only [expanded,List.map_map,Function.comp_def]
    refine le_trans (sum_le _ _ _ (fun j _ => (RationalStop.Integer.visits D.plan depth _).trans u)) ?_
    rw [List.length_finRange]
  have a : U^4 ≤ (r+1)*U^(P*depth+4) := (Nat.pow_le_pow_right p
    (show 4 ≤ P*depth+4 by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  have b : r*U^(P*depth+3) ≤ (r+1)*U^(P*depth+4) :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right p (by omega))
  have h₁ := Nat.mul_le_mul_left (4*bs.length+2*WindowPower.visits bs) a
  have h₂ := Nat.mul_le_mul_left (4*bs.length*2^depth) b
  apply le_trans (Nat.add_le_add (Nat.add_le_add startup (cache_reads s t γ n bs))
    (Nat.mul_le_mul count step))
  unfold constant
  dsimp only [U] at h₁ h₂ ⊢
  rw [pow_add ((base s)^t) (P*depth) 3] at h₂
  linarith only [h₁,h₂]


end ThinMatmul.BudgetTransfer.FixedTests
