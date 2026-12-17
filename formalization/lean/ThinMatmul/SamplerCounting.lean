import ThinMatmul.PacketExpansion

/-!
Finite sample spaces for the two existence arguments in Lemma A.2.
Each row makes D independent draws with replacement. An event requires
that all draws in a prescribed set of rows pass one fixed test.
-/
namespace ThinMatmul.Sampler
open WeightedRows
variable {I J α β : Type}

/-- Enumerate subsets in the order inherited from the ambient list. -/
def subsets : List I → List (List I)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem subsets_length (l : List I) : (subsets l).length = 2 ^ l.length := by
  induction l <;> simp [subsets, *, Nat.pow_succ] <;> omega

theorem subsets_spec {l s : List I} : s ∈ subsets l ↔ s.Sublist l := by
  induction l generalizing s with
  | nil => simp [subsets]
  | cons a l ih =>
    rw [subsets, List.mem_append, List.mem_map]
    constructor
    · rintro (h|⟨u,h,rfl⟩)
      · exact (ih.mp h).cons _
      · exact (ih.mp h).cons_cons _
    · intro h
      cases h with
      | cons _ h => exact .inl (ih.mpr h)
      | cons_cons _ h => exact .inr ⟨_, ih.mpr h, rfl⟩

def sets (l : List I) (k : Nat) := (subsets l).filter (fun s => decide (s.length = k))

theorem sets_spec {s l : List I} {k : Nat} :
    s ∈ sets l k ↔ s.Sublist l ∧ s.length = k := by
  simp only [sets, List.mem_filter, subsets_spec, decide_eq_true_eq]

theorem canon [DecidableEq I] {l s : List I} (hl : l.Nodup) (hs : s.Nodup)
    (sub : s ⊆ l) :
    ∃ t ∈ sets l s.length, t.Perm s := by
  let t := l.filter (fun x => decide (x ∈ s))
  have st : t.Sublist l := List.filter_sublist
  have h : t.Perm s := by
    apply (List.perm_ext_iff_of_nodup (st.nodup hl) hs).mpr
    intro i
    simp [t]
    exact fun h => sub h
  exact ⟨t, sets_spec.mpr ⟨st, h.length_eq⟩, h⟩

theorem hits_count [DecidableEq I] {l s : List I} (hl : l.Nodup) (hs : s.Nodup)
    (sub : s ⊆ l) : l.countP (fun x => decide (x ∈ s)) = s.length := by
  rw [List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hl) hs).mpr
  simp
  exact fun _ h => sub h

theorem miss_count [DecidableEq I] {l s : List I} (hl : l.Nodup) (hs : s.Nodup)
    (sub : s ⊆ l) : l.countP (fun x => decide (x ∉ s)) = l.length - s.length := by
  rw [← hits_count hl hs sub]
  suffices h : l.countP (fun x => decide (x ∉ s)) + l.countP (fun x => decide (x ∈ s))
      = l.length by omega
  clear hl sub
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.countP_cons, List.countP_cons, List.length_cons]
    by_cases h : a ∈ s <;> simp [h] at * <;> omega

theorem words_length (l : List I) (D : Nat) : (words l D).length = l.length ^ D := by
  induction D with
  | zero => simp [words]
  | succ d ih =>
    simp only [words, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, ih, Nat.pow_succ, Nat.mul_comm]

theorem word_count (l : List I) (D : Nat) (test : I → Bool) :
    (words l D).countP (fun xs => xs.all test) = (l.countP test) ^ D := by
  induction D with
  | zero => simp [words]
  | succ d ih =>
    rw [words, List.countP_flatMap, Nat.pow_succ, ← ih]
    clear ih
    generalize words l d = ws at *
    induction l with
    | nil => simp
    | cons a l step =>
      rw [List.map_cons, List.sum_cons, step, List.countP_cons, Function.comp_apply,
        List.countP_map]
      cases h : test a <;> simp [h, Function.comp_def, Nat.mul_add, Nat.add_comm]

/-- An assignment to every key in l, each chosen independently from L. -/
def draws [DecidableEq I] (L : List (List J)) : List I → List (I → List J)
  | [] => [fun _ => []]
  | i :: l => L.flatMap fun x =>
    (draws L l).map fun f j => if j = i then x else f j

theorem draws_length [DecidableEq I] (L : List (List J)) (l : List I) :
    (draws L l).length = L.length ^ l.length := by
  induction l with
  | nil => simp [draws]
  | cons i l ih =>
    simp only [draws, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate_nat, ih, List.length_cons, Nat.pow_succ, Nat.mul_comm]

theorem draws_spec [DecidableEq I] {L : List (List J)} {l : List I} {f : I → List J}
    (hf : f ∈ draws L l) : ∀ i ∈ l, f i ∈ L := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    rw [draws, List.mem_flatMap] at hf
    obtain ⟨x,hx,g,hg,rfl⟩ := by simpa only [List.mem_map] using hf
    intro i hi
    by_cases h : i = a
    · simpa [h] using hx
    · simpa [h] using ih hg i (by simpa [h] using hi)

def event (l : List I) (key : I → Bool) (pass : List J → Bool) (f : I → List J) :=
  l.all (fun i => !key i || pass (f i))

theorem event_spec {l : List I} {key : I → Bool} {pass : List J → Bool}
    {f : I → List J} :
    event l key pass f ↔ ∀ i ∈ l, key i → pass (f i) := by
  simp [event, List.all_eq_true]
  grind

theorem event_count [DecidableEq I] (L : List (List J)) (l : List I)
    (hl : l.Nodup) (key : I → Bool) (pass : List J → Bool) :
    (draws L l).countP (event l key pass) =
      L.countP pass ^ l.countP key * L.length ^ (l.length - l.countP key) := by
  induction l with
  | nil => simp [draws, event]
  | cons i l ih =>
    obtain ⟨ni,nd⟩ := List.nodup_cons.mp hl
    have hc := List.countP_le_length (p := key) (l := l)
    have ev (x : List J) (f : I → List J) :
        event (i::l) key pass (fun j => if j = i then x else f j) =
          ((!key i || pass x) && event l key pass f) := by
      simp only [event, List.all_cons, ite_true]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      have : ∀ j ∈ l, j ≠ i := by grind
      grind
    rw [draws, List.countP_flatMap, List.countP_cons, List.length_cons]
    have hj := ih nd
    generalize draws L l = fs at *
    have factor :
        (L.map fun x => (fs.map fun f j => if j = i then x else f j).countP
          (event (i :: l) key pass)).sum =
          (if key i then L.countP pass else L.length) * fs.countP (event l key pass) := by
      clear hj ih
      induction L with
      | nil => simp
      | cons x L step =>
        rw [List.map_cons, List.sum_cons, step, List.countP_map, List.countP_cons]
        cases hk : key i <;> cases hp : pass x <;>
          simp [Function.comp_def, ev, hk, hp, Nat.add_mul, Nat.add_comm]
    simp only [Function.comp_def] at *
    rw [factor, hj]
    cases hk : key i
    · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      rw [show l.length+1 - l.countP key = (l.length - l.countP key)+1 by omega, Nat.pow_succ]
      ac_rfl
    · simp only [ite_true, Nat.add_sub_add_right, Nat.pow_succ]
      ac_rfl

/-- A finite union bound for an arbitrary list of tests. -/
theorem union_bound (xs : List α) (es : List β) (e : β → α → Bool) :
    xs.countP (fun x => es.any (fun b => e b x)) ≤ (es.map fun b => xs.countP (e b)).sum := by
  induction es with
  | nil => simp
  | cons b es ih =>
    rw [List.map_cons, List.sum_cons]
    refine Nat.le_trans ?_ (Nat.add_le_add_left ih _)
    clear ih
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.countP_cons,List.countP_cons,List.countP_cons,List.any_cons]
      split <;> split <;> split <;> simp_all <;> omega

theorem avoid (xs : List α) (es : List β) (e : β → α → Bool)
    (h : (es.map (fun b => xs.countP (e b))).sum < xs.length) :
    ∃ x ∈ xs, ∀ b ∈ es, ¬e b x := by
  have u := union_bound xs es e
  have neq : xs.countP (fun x => es.any (fun b => e b x)) ≠ xs.length := by omega
  rw [Ne, List.countP_eq_length] at neq
  exact Classical.byContradiction fun contra => neq fun x hx => by
    by_cases h : (es.any (fun b => e b x)) = true
    · exact h
    · exact False.elim (contra ⟨x,hx,fun b hb he => h (List.any_eq_true.mpr ⟨b,hb,he⟩)⟩)

def instances [DecidableEq I] (l : List I) (m : List J) (D : Nat) :=
  draws (words m D) l

def rectangles (l : List I) (m : List J) (k t : Nat) :=
  (sets l k).flatMap fun s => (sets m t).map fun r => (s,r)

theorem mem_rectangles {l : List I} {m : List J} {k t : Nat} {s : List I} {r : List J} :
    (s,r) ∈ rectangles l m k t ↔ s.Sublist l ∧ s.length = k ∧ r.Sublist m ∧ r.length = t := by
  simp [rectangles, List.mem_flatMap, sets_spec]
  grind

theorem rect_length (l : List I) (m : List J) (k t : Nat) :
    (rectangles l m k t).length = (sets l k).length * (sets m t).length := by
  simp only [rectangles, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate_nat]

theorem instances_length [DecidableEq I] (l : List I) (m : List J) (D : Nat) :
    (instances l m D).length = m.length ^ (D * l.length) := by
  rw [instances, draws_length, words_length, Nat.pow_mul]

theorem spec [DecidableEq I] {l : List I} {m : List J} {D : Nat} {f : I → List J}
    (hf : f ∈ instances l m D) : ∀ i ∈ l, (f i).length = D := by
  intro i hi
  exact ((mem_words _ _ _).mp (draws_spec hf i hi)).1

def restrictTo [DecidableEq I] (l : List I) (test : List J → J → Bool)
    (e : List I × List J) := event l (fun i => decide (i ∈ e.1)) (fun r => r.all (test e.2))

theorem rect_sum [DecidableEq I] {l : List I} (m : List J) (D k t z : Nat)
    (hl : l.Nodup) (test : List J → J → Bool)
    (cnt : ∀ r, r.Sublist m → r.length = t → m.countP (test r) = z) :
    ((rectangles l m k t).map fun e =>
      (instances l m D).countP (restrictTo l test e)).sum =
    (sets l k).length * (sets m t).length *
    (z ^ (D*k) * m.length ^ (D*(l.length-k))) := by
  have h : ∀ e ∈ rectangles l m k t, (instances l m D).countP (restrictTo l test e) =
      z ^ (D*k) * m.length ^ (D*(l.length-k)) := by
    rintro ⟨s,r⟩ he
    obtain ⟨hs,sk,hr,rt⟩ := mem_rectangles.mp he
    simp only [instances, restrictTo, event_count _ _ hl, hits_count hl (hs.nodup hl) hs.subset,
      sk, word_count, cnt r hr rt, words_length, Nat.pow_mul]
  rw [List.map_congr_left h, List.map_const', List.sum_replicate_nat, rect_length]

/-- A selected set of forbidden rectangles is avoidable as soon as their
union bound has mass less than that of the whole sample space. -/
theorem no_rectangles [DecidableEq I] [DecidableEq J] {l : List I} {m : List J}
    (D k t z : Nat) (hl : l.Nodup) (hm : m.Nodup) (test : List J → J → Bool)
    (cnt : ∀ r, r.Sublist m → r.length = t → m.countP (test r) = z)
    (perm : ∀ r s, r.Perm s → ∀ i, test r i = test s i)
    (few : (sets l k).length * (sets m t).length *
           (z ^ (D*k) * m.length ^ (D*(l.length-k))) < m.length ^ (D*l.length)) :
    ∃ f : I → List J, (∀ i ∈ l, (f i).length = D) ∧
      ∀ s : List I, s.Nodup → s ⊆ l → s.length = k →
      ∀ r : List J, r.Nodup → r ⊆ m → r.length = t →
        ¬ ∀ i ∈ s, ∀ j ∈ f i, test r j := by
  rw [← instances_length, ← rect_sum m D k t z hl test cnt] at few
  obtain ⟨f,hf,h⟩ := avoid _ _ _ few
  refine ⟨f,spec hf,?_⟩
  intro s ns ss sk r nr sr rt all
  obtain ⟨a,ha,pa⟩ := canon hl ns ss
  obtain ⟨b,hb,pb⟩ := canon hm nr sr
  obtain ⟨sa,al⟩ := sets_spec.mp ha
  obtain ⟨sb,bl⟩ := sets_spec.mp hb
  apply h (a,b) (mem_rectangles.mpr ⟨sa,al.trans sk,sb,bl.trans rt⟩)
  apply event_spec.mpr
  intro i hi hia
  apply List.all_eq_true.mpr
  intro j hj
  rw [perm b r pb]
  exact all i (pa.mem_iff.mp (of_decide_eq_true hia)) j hj

end ThinMatmul.Sampler
