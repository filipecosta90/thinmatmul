import RationalStopData

/-! Count lookups even when the recursive expansion asks about the
same node more than once. We bound the full unpruned tree, which gives
a polynomial in the powered dimensions for a fixed base program. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open GradedExpansion WeightedRows WindowPower
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {X S : Type} {P t : ℕ}

private theorem sum_le {Y : Type} (l : List Y) (f : Y → ℕ) (k : ℕ)
    (h : ∀ y ∈ l, f y ≤ k) : (l.map f).sum ≤ l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a List.mem_cons_self)

variable (p : Plan K X t P)

/-- Record each call to the stopping test alongside the list it returns.
The work count is kept even for a stopped node. -/
def trace : ℕ → X → List (Term K X) × ℕ
  | 0, x => ([⟨0,x,1⟩],0)
  | j+1, x =>
    if p.stored (j+1) x then ([⟨j+1,x,1⟩],1)
    else
      let rest := (p.edges j x).map fun e =>
        let out := trace j (p.prev j x e)
        (out.1.map (extend (p.mul j x e)),out.2)
      (rest.flatMap Prod.fst,1+(rest.map Prod.snd).sum)

theorem trace_eq (j : ℕ) (x : X) : (trace p j x).1 = p.expand j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [trace,Plan.expand]
    split
    · rfl
    simp only [List.flatMap_map,ih]

theorem visits (j : ℕ) (x : X) : (trace p j x).2 ≤ ((P+1)^t+1)^j := by
  induction j generalizing x with
  | zero => simp [trace]
  | succ j ih =>
    rw [trace]
    have h : 1 ≤ ((P+1)^t+1)^j := Nat.one_le_pow j _ (by omega)
    split
    · exact Nat.one_le_pow _ _ (by omega)
    simp only [List.map_map,Function.comp_def]
    have len : (p.edges j x).length ≤ (P+1)^t := by
      apply List.length_filter_le .. |>.trans
      simp [ScanCircuit.words_length,Plan.letters]
    rw [Nat.pow_succ',Nat.add_mul,one_mul,add_comm (_^t*_)]
    exact Nat.add_le_add h ((sum_le _ _ _ (fun e _ => ih _)).trans (Nat.mul_le_mul_right _ len))

variable (s : Schedule S)

omit [Lean.Grind.CommRing K] in
theorem branching (large : 2 ≤ s.size) (t P : ℕ) :
    (P+1)^t+1 ≤ 2*(s.size^t)^P := by
  have base : P+1 ≤ s.size^P :=
    (Nat.lt_two_pow_self (n:=P)).trans_le (Nat.pow_le_pow_left large P)
  have h : (P+1)^t ≤ (s.size^t)^P := by
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left base _
  have q := Nat.one_le_pow t (P+1) (by omega)
  omega

theorem seeds (large : 2 ≤ s.size) (xs : List X) (D : ℕ) :
    (xs.map fun x => (trace p D x).2).sum ≤
      xs.length * (2^D * (s.size^t)^(P*D)) := by
  apply le_trans (sum_le _ _ _ (fun x _ => visits p D x))
  apply Nat.mul_le_mul_left
  simpa only [mul_pow,pow_mul] using Nat.pow_le_pow_left (branching s large t P) D


/-- Each test may inspect both tables of each interval. Charge a full
linear search of every table, even when a lookup succeeds early. -/
def inspections (T : List (Record S)) :=
  (T.map fun z => z.yes.length + z.no.length).sum

theorem book_bound (ps : List (Panel S)) (large : 2 ≤ s.size) (t : ℕ) :
    inspections (book s t ps) ≤ 2*ps.length*(s.size^t)^3 := by
  have h : t+1 ≤ s.size^t :=
    (Nat.lt_two_pow_self (n:=t)).trans_le (Nat.pow_le_pow_left large _)
  have i := key_count s t (show 0 < s.size by omega)
  have k := i.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2))
  simp only [inspections,book,List.map_map,Function.comp_def,prepare,table,List.length_map,
    List.map_const',List.sum_replicate_nat]
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add k k)).trans_eq (by ring)

variable {J : Type} {I x y k r : ℕ} (D : StoppedList.Data K (Tuple S t) I x y k r t P)

def expanded (d : ℕ) :=
  (List.finRange r).map fun w => let z := trace D.plan d (D.slot w)
                                 (z.1.map (w,·),z.2)

theorem expanded_eq (d : ℕ) :
    (expanded D d).flatMap Prod.fst = D.wires d := by
  simp only [expanded,List.flatMap_map,trace_eq,StoppedList.Data.wires]

theorem stopped_bound (ps : List (Panel S)) (large : 2 ≤ s.size) (d : ℕ) :
    ((expanded D d).map Prod.snd).sum * inspections (book s t ps) ≤
      r * (2^d*(s.size^t)^(P*d)) * (2*ps.length*(s.size^t)^3) := by
  apply Nat.mul_le_mul _ (book_bound s ps large t)
  simp only [expanded,List.map_map,Function.comp_def]
  have h := seeds D.plan s large ((List.finRange r).map D.slot) d
  simpa only [List.map_map,List.length_map,List.length_finRange,Function.comp_def] using h

end ThinMatmul.RationalStop.Integer
