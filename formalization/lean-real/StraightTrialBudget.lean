import StraightTrials

/-! Size of the generated candidate tables, the number of integer
additions and multiplications in their scores, and the largest integer
in any partial product or partial sum. -/
namespace ThinMatmul.Sampler.Greedy

private theorem sum_le {α : Type} (l : List α) (f : α → Nat) (n : Nat)
    (h : ∀ x ∈ l, f x ≤ n) : (l.map f).sum ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,Nat.add_comm _ n]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

private theorem prod_le (l : List Nat) (n : Nat)
    (h : ∀ x ∈ l, x ≤ n) : l.prod ≤ n^l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons,List.prod_cons,Nat.pow_succ,Nat.mul_comm _ n]
    exact Nat.mul_le_mul (h x List.mem_cons_self) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

theorem cost_bound {q : Matrix} {z t : Nat}
    (rows : q.length ≤ 2^z) (cols : ∀ r ∈ q, r.length ≤ t) : cost q ≤ 2^z*(t+1) := by
  rw [cost,Nat.mul_succ]
  exact Nat.add_le_add (Nat.le_trans (sum_le _ _ _ cols) (Nat.mul_le_mul_right t rows)) rows

theorem partial_bound {q : Matrix} {z t m : Nat}
    (rows : q.length ≤ 2^z) (cols : ∀ r ∈ q, r.length ≤ t ∧ ∀ c ∈ r, c ≤ m) :
    (∀ r ∈ q, ∀ v : List Nat, v.Sublist r → v.prod ≤ 2^(m*t)) ∧
    (∀ l : Matrix, l.Sublist q → value l ≤ 2^(z+m*t)) := by
  have p (r : List Nat) (h : r ∈ q) (v : List Nat) (sub : v.Sublist r) :
      v.prod ≤ 2^(m*t) := by
    apply Nat.le_trans (prod_le _ m (fun x hx => (cols r h).2 x (sub.subset hx)))
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_trans sub.length_le (cols r h).1))
  refine ⟨p,?_⟩
  intro l h
  rw [value,Nat.pow_add]
  apply Nat.le_trans (sum_le _ _ (2^(m*t)) (fun r hr => p r (h.subset hr) r (List.Sublist.refl _)))
  exact Nat.mul_le_mul_right _ (Nat.le_trans h.length_le rows)

structure Budget (tables : List Matrix) (t m z : Nat) : Prop where
  trials : tables.length ≤ t*m
  arithmetic : (tables.map cost).sum ≤ t*m*(2^z*(t+1))
  alphabet : ∀ q ∈ tables, ∀ r ∈ q, ∀ c ∈ r, c ≤ m
  product : ∀ q ∈ tables, ∀ r ∈ q, ∀ v : List Nat, v.Sublist r → v.prod ≤ 2^(m*t)
  sums : ∀ q ∈ tables, ∀ l : Matrix, l.Sublist q → value l ≤ 2^(z+m*t)
  threshold : ∀ k ≤ t, m^k ≤ 2^(m*t)

variable {I J : Type} [DecidableEq I]

theorem schedule_budget (a : List J) (test : List J → J → Bool) (t : List I)
    (E : List (Rect I J)) {z : Nat} (h : E.length ≤ 2^z) :
    Budget (schedule a test t E).2 t.length a.length z := by
  obtain ⟨count,len⟩ := schedule_count a test t E
  have rows := fun q hq => Nat.le_trans (len q hq).1 h
  have bit := fun q hq => partial_bound (rows q hq) (len q hq).2
  refine ⟨count,?_,fun q hq r hr => ((len q hq).2 r hr).2,
    fun q hq => (bit q hq).1,fun q hq => (bit q hq).2,?_⟩
  · exact Nat.le_trans (sum_le _ _ (2^z*(t.length+1)) (fun q hq =>
      cost_bound (rows q hq) (fun r hr => ((len q hq).2 r hr).1)))
      (Nat.mul_le_mul_right _ count)
  · intro k hk
    rw [Nat.pow_mul]
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) hk)

omit [DecidableEq I] in
theorem rectangle_count (l : List I) (a : List J) (k v : Nat) :
    (rectangles l a k v).length ≤ 2^(l.length+a.length) := by
  rw [rect_length,Nat.pow_add,← subsets_length,← subsets_length]
  exact Nat.mul_le_mul (List.length_filter_le _ _) (List.length_filter_le _ _)

theorem level_count (u n : Nat) :
    (levels u n).length ≤ n*2^(3*u) := by
  induction n with
  | zero => simp [levels]
  | succ n ih =>
    rw [levels,List.length_append,Nat.succ_mul]
    apply Nat.add_le_add ih
    have h := rectangle_count (List.finRange (2*u)) (List.finRange u) (n+1) (10*(n+1))
    rwa [List.length_finRange,List.length_finRange,show 2*u+u = 3*u by omega] at h

def packetTables (w d k D : Nat) :=
  schedule (List.finRange (4*w)) (fun r i => decide (i ∉ r)) (timeline (List.range d) D)
    (rectangles (List.range d) (List.finRange (4*w)) k (ScanCost.cutoff w 384))

theorem packet_budget (w d k D : Nat) :
    (packetTables w d k D).1 = packet w d k D ∧
    Budget (packetTables w d k D).2 (D*d) (4*w) (d+4*w) := by
  refine ⟨schedule_run ..,?_⟩
  have h := schedule_budget (List.finRange (4*w)) (fun r i => decide (i ∉ r))
    (timeline (List.range d) D) _ (rectangle_count (List.range d) (List.finRange (4*w)) k (ScanCost.cutoff w 384))
  simpa only [packetTables,timeline_length,List.length_range,List.length_finRange] using h

def graphTables (u : Nat) :=
  schedule (List.finRange u) (fun r i => decide (i ∈ r))
    (timeline (List.finRange (2*u)) 16) (levels u ((2*u)/384))

theorem graph_budget (u : Nat) :
    (graphTables u).1 = outgoing u ∧
    Budget (graphTables u).2 (16*(2*u)) u (4*u) := by
  have count : (levels u ((2*u)/384)).length ≤ 2^(4*u) := by
    rw [show 4*u = u+3*u by omega,Nat.pow_add]
    exact Nat.le_trans (level_count _ _)
      (Nat.mul_le_mul_right _ (Nat.le_trans (by omega : (2*u)/384 ≤ u)
        (Nat.le_of_lt Nat.lt_two_pow_self)))
  refine ⟨schedule_run ..,?_⟩
  have h := schedule_budget (List.finRange u) (fun r i => decide (i ∈ r))
    (timeline (List.finRange (2*u)) 16) _ count
  simpa only [graphTables,timeline_length,List.length_finRange] using h

end ThinMatmul.Sampler.Greedy
