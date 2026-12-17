import CurveBudget

/-! Bounds on the total exchanges that each omitted leg must finance
before the convolution returns its digit. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open MultiState (Leg)
open ThinMatmul.Dyadic (Pair frac level)
open Population (ell r)
open SingleRun (mesh)
open PackedHistory (Batch)
open RealScores (logarithm)
open Real (log)
noncomputable section
variable {w : Choice} {ps u v : List Pair} {n d s : ℕ} {q : Pair} {z : Leg → ℝ}
  {bands : List ℕ}

def exchange (i : Fin 3) (l : List Batch) := (l.map (fun b => if b.held = i then b.k else 0)).sum

theorem band_duration (n j : ℕ) : duration (Table.bandPairs n j) = log 2 := by
  let l := level n
  have h := Dyadic.band_path (Dyadic.visits_pos j l) (Dyadic.stride_pos j l) (Dyadic.visits j l)
  rw [Nat.add_mul,(Dyadic.stride_spec j l).1,← Nat.mul_two] at h
  have e := Dyadic.duration_path logarithm h
  change duration (Table.bandPairs n j) = log (((2^j*2:ℕ):ℝ)) - log ((2^j:ℕ):ℝ) at e
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by norm_num)] at e
  linarith only [e]

theorem duration_add (u v : List Pair) : duration (u++v) = duration u+duration v := by
  simp [duration,times,Gains.duration,Dyadic.times]

theorem duration_eq (n : ℕ) (bs : List ℕ) :
    duration (Table.part n bs) = (bs.length:ℝ) * log 2 := by
  induction bs with
  | nil => simp [duration,times,Gains.duration,Dyadic.times,Table.part]
  | cons j l ih =>
    rw [show Table.part n (j::l) = Table.bandPairs n j ++ Table.part n l by rfl,
      duration_add,ih,band_duration,List.length_cons,Nat.cast_succ]
    ring

theorem interval (hn : 257 ≤ n) (hb : bands ∈ mesh n) :
    ∃ l v, l ++ Table.part n bands ++ v = pairs n := by
  obtain ⟨u,v,e⟩ := List.append_of_mem hb
  refine ⟨u.flatMap (Table.part n),v.flatMap (Table.part n),?_⟩
  rw [← table_flat hn,e,List.flatMap_append,List.flatMap_cons,List.append_assoc]

theorem pair_valid (n : ℕ) (p : Pair) (h : p ∈ pairs n) : p.Valid :=
  (Dyadic.path _ _).valid p h

theorem one_log : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

namespace Table
variable {T : Table s n}

theorem exchange_step (T : Table s n) (i : Leg) (hq : q.Valid) :
    (exchange (idx i) (T.pair q):ℝ) ≤ T.charge i q := by
  rw [charge,← load_eq q]
  change _ ≤ frac ℝ q * ((((T.pair q).map fun b => if b.held = idx i then b.s else 0).sum:ℕ):ℝ)
  have h : ∀ b ∈ T.pair q, b.k = b.s/q.u := fun b m => (T.bound m).2
  generalize T.pair q = l at *
  induction l with
  | nil => simp [exchange]
  | cons b l ih =>
    have e := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    have a : ((if b.held = idx i then b.k else 0:ℕ):ℝ) ≤
        frac ℝ q * ((if b.held = idx i then b.s else 0:ℕ):ℝ) := by
      split
      · rw [h b List.mem_cons_self]
        exact (exchanged hq b.s).1
      · simp
    simp only [exchange,List.map_cons,List.sum_cons,Nat.cast_add,mul_add] at *
    exact add_le_add a e

theorem exchange_interval (T : Table s n) (i : Leg) (u : List Pair) (good : ∀ q ∈ u, q.Valid) :
    (exchange (idx i) (u.reverse.flatMap T.pair):ℝ) ≤ T.due i u := by
  induction u with
  | nil => simp [exchange,due]
  | cons q u ih =>
    have h := ih (fun _ a => good _ (List.mem_cons_of_mem _ a))
    have e := T.exchange_step i (good _ List.mem_cons_self)
    simp only [exchange,due,List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.map_append,List.sum_append,Nat.cast_add,List.map_cons,List.sum_cons] at *
    exact (add_le_add h e).trans_eq (add_comm _ _)

theorem exchange_group (T : Table s n) (i : Leg) (hn : 257 ≤ n)
    (hb : bands ∈ mesh n) : (exchange (idx i) (T.group bands):ℝ) ≤ T.due i (part n bands) := by
  obtain ⟨u,v,h⟩ := Splits.interval (bands:=bands) hn hb
  have valid : ∀ q ∈ part n bands, q.Valid := fun q a => pair_valid n q (by
    rw [← h]; exact List.mem_append_left _ (List.mem_append_right _ a))
  have e := T.exchange_interval i _ valid
  simpa only [part,List.reverse_flatMap,List.flatMap_assoc,Function.comp_def] using! e

theorem loan_score (law : Gains.Law axes z) (hn : 257 ≤ n)
    (ok : Balanced z T.choose (pairs n)) (i : Leg) (g : 0 ≤ rate z i)
    (hb : bands ∈ mesh n) :
    (exchange (idx i) (T.group bands):ℝ) ≤
      6214*s+4*n*r n+(s:ℝ)*rate z i*(r n*ell n) := by
  obtain ⟨l,v,h⟩ := Splits.interval (bands:=bands) hn hb
  have len : (bands.length:ℝ) ≤ r n*(ell n:ℝ) := by
    exact_mod_cast PackedPool.group_length (Population.level_ell n).1 (Population.ell_pos n) hb
  have a : duration (part n bands) ≤ (r n:ℝ)*ell n := by
    rw [duration_eq]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) one_log).trans len
  have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (s:ℝ)*rate z i by positivity)
  have h' := h
  rw [List.append_assoc] at h'
  have e := (abs_le.mp (score_bound law (by omega) ok s i _ _ h')).2
  have f := (abs_le.mp (score_bound law (by omega) ok s i _ _ h)).1
  rw [duration_add,T.charge_eq i h] at e
  apply (T.exchange_group i hn hb).trans
  linarith only [e,f,b,show 0 ≤ (s:ℝ)*rate z i*(r n*ell n) by positivity]

end Table
end
end ThinMatmul.Aspect.Splits
