import HistoryScheduleActual

/-! An implementation of passive room addressing by a single paired list
traversal. It neither computes a numeric `idxOf` nor carries out a second
random access. Only equality on the source keys is needed. -/
set_option maxHeartbeats 700000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost
open IntegralAlgebra.VectorBranch (On Selected)
open PackedHistory (History Batch)
open SingleRun (ranks)
open LiveCap.Computed.Unrank
variable {A X Y : Type} {l : List Batch}

def probe (test : A → A → Invoice Bool) (x : A) :
    List A → List X → Invoice (Option X)
  | a::as,y::ys =>
    let c := test x a
    if c.value then ⟨some y,c.bits+8⟩
    else let t := probe test x as ys; ⟨t.value,c.bits+t.bits+8⟩
  | _,_ => ⟨none,2⟩

theorem probe_eq [DecidableEq A] (test : A → A → Invoice Bool)
    (ok : ∀ i j, (test i j).value = true ↔ i = j) (x : A)
    (as : List A) (ys : List X) (hx : x ∈ as) :
    (probe test x as ys).value = ys[as.idxOf x]? := by
  induction as generalizing ys with
  | nil => simp at hx
  | cons a as ih =>
    cases ys with
    | nil => simp [probe]
    | cons y ys =>
      by_cases h : x = a
      · subst a; simp [probe,ok]
      have m : x ∈ as := (List.mem_cons.mp hx).resolve_left h
      simpa [probe,ok,h,Ne.symm h,List.idxOf_cons] using ih ys m

theorem probe_cost (test : A → A → Invoice Bool) {c : ℕ}
    (small : ∀ i j, (test i j).bits ≤ c) (x : A)
    (as : List A) (ys : List X) :
    (probe test x as ys).bits ≤ 2 + as.length*(c+8) := by
  induction as generalizing ys with
  | nil => simp [probe]
  | cons a as ih =>
    cases ys with
    | nil => simp [probe]
    | cons y ys =>
      have e := small x a
      have h := ih ys
      simp only [probe,List.length_cons,Nat.succ_mul]
      split <;> dsimp only <;> omega

theorem probe_serial [DecidableEq A] [DecidableEq X] (test : A → A → Invoice Bool)
    (ok : ∀ i j, (test i j).value = true ↔ i = j) (x : A)
    (sa : Schedule A) (sy : Schedule X) (d : sa.entries.Nodup) (e : sy.entries.Nodup)
    (fit : Nonempty (A ↪ X)) :
    (probe test x sa.entries sy.entries).value = some (serial sa sy fit x) := by
  rw [probe_eq test ok x _ _ (sa.covers _)]
  have h : sa.entries.length ≤ sy.entries.length := by
    obtain ⟨i⟩ := fit
    have sub : (sa.entries.map i) ⊆ sy.entries := fun {_} _ => sy.covers _
    simpa using ((d.map i.injective).subperm sub).length_le
  have lt := (List.idxOf_lt_length_of_mem (sa.covers x)).trans_le h
  rw [List.getElem?_eq_getElem lt]
  simp only [serial,normalized sa d,normalized sy e,Function.Embedding.coeFn_mk]

def compareRanks : {l : List Batch} → (x y : History l) → Run Bool
  | [],_,_ => ⟨true,2,1⟩
  | _::_,x,y =>
    let t := compareRanks x.2 y.2
    ⟨t.value && decide (x.1 = y.1),t.ops+8,max t.peak (max x.1.val y.1.val)⟩

theorem compare_eq (x y : History l) : (compareRanks x y).value = true ↔ x = y := by
  induction l with
  | nil => cases x; cases y; simp [compareRanks]
  | cons b l ih =>
    simp only [compareRanks,Bool.and_eq_true,decide_eq_true_eq,ih,Prod.ext_iff,and_comm]

theorem compare_price (x y : History l) :
    tariff (compareRanks x y) ≤ (8*l.length+2)*(2*height l+1)^2 := by
  have h : (compareRanks x y).ops = (tests x y).ops ∧
      (compareRanks x y).peak ≤ (tests x y).peak := by
    induction l with
    | nil => exact ⟨rfl,le_rfl⟩
    | cons b l ih =>
      simp only [compareRanks,tests,(ih x.2 y.2).1]
      exact ⟨trivial,max_le_max (ih x.2 y.2).2 (le_max_right ..)⟩
  refine Nat.mul_le_mul (h.1.trans (tests_cost x y).1).le (Nat.pow_le_pow_left
    (Nat.succ_le_succ ?_) _)
  by_cases z : (compareRanks x y).peak = 0
  · rw [z]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr
    ((h.2.trans (tests_cost x y).2).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

abbrev Source (x : History l) (ys : List Y) := Σ _ : Selected 0 x, On ys

def compare {x : History l} {ys : List Y} [DecidableEq Y] (fee : ℕ)
    (u v : Source x ys) : Invoice Bool :=
  let c := compareRanks u.1.val v.1.val
  ⟨c.value && decide (u.2.val = v.2.val),tariff c+fee+8⟩

theorem compare_ok {x : History l} {ys : List Y} [DecidableEq Y] (fee : ℕ)
    (u v : Source x ys) : (compare fee u v).value = true ↔ u = v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,d⟩ := v
  simp only [compare,Bool.and_eq_true,compare_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨e,f⟩
    obtain rfl : a = c := Subtype.ext e
    obtain rfl : b = d := Subtype.ext f
    rfl
  · rintro e
    cases e
    exact ⟨rfl,rfl⟩

end ThinMatmul.ChainRows.Prefix.HistoryCost
