import StraightSampler

/-! Eager form of the deterministic search. Each cell of a candidate
table is a count between zero and the alphabet size. The acceptance
test multiplies across each row and sums the products. -/
namespace ThinMatmul.Sampler.Greedy
variable {I J : Type} [DecidableEq I]

abbrev Matrix := List (List Nat)

def value (q : Matrix) := (q.map List.prod).sum

def cost (q : Matrix) := (q.map List.length).sum + q.length

variable (a : List J) (test : List J → J → Bool)

def table (E : List (Rect I J)) (t : List I) : Matrix :=
  E.map fun e => t.map fun i => if i ∈ e.1 then a.countP (test e.2) else a.length

theorem value_table (E : List (Rect I J)) (t : List I) :
    value (table a test E t) = mass a test E t := by
  simp only [value,table,List.map_map,Function.comp_def,mass,ways]

def candidates (E : List (Rect I J)) (i : I) (t : List I) :=
  a.map fun j => (j,table a test (left test E i j) t)

def pick (bound : Nat) (l : List (J × Matrix)) :=
  (l.find? (fun p => decide (value p.2 < bound))).map Prod.fst

theorem pick_eq (E : List (Rect I J)) (i : I) (t : List I) :
    pick (a.length^t.length) (candidates a test E i t) = a.find? (good a test E i t) := by
  unfold candidates pick
  generalize a = b
  suffices ∀ l : List J, ((l.map fun j => (j,table b test (left test E i j) t)).find?
      (fun p => decide (value p.2 < b.length^t.length))).map Prod.fst =
        l.find? (good b test E i t) from this b
  intro l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.find?_cons,List.find?_cons,value_table]
    unfold good at *
    split <;> simp_all

def schedule : List I → List (Rect I J) → (I → List J) × List Matrix
  | [],_ => (fun _ => [],[])
  | i::t,E =>
    let l := candidates a test E i t
    match pick (a.length^t.length) l with
    | none => (fun _ => [], l.map Prod.snd)
    | some j =>
      let v := schedule t (left test E i j)
      (fun k => if k=i then j :: v.1 k else v.1 k, l.map Prod.snd ++ v.2)

theorem schedule_run (t : List I) (E : List (Rect I J)) :
    (schedule a test t E).1 = run a test t E := by
  induction t generalizing E with
  | nil => rfl
  | cons i t ih =>
    simp only [schedule,run,pick_eq]
    cases h : a.find? (good a test E i t) <;> simp [ih]

private theorem table_count (E : List (Rect I J)) (t : List I) :
    (table a test E t).length = E.length ∧
      ∀ row ∈ table a test E t, row.length = t.length ∧ ∀ c ∈ row, c ≤ a.length := by
  refine ⟨List.length_map _,?_⟩
  intro row h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  refine ⟨List.length_map _,?_⟩
  intro c hc
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
  split
  · exact List.countP_le_length
  · exact Nat.le_refl _

theorem schedule_count (t : List I) (E : List (Rect I J)) :
    (schedule a test t E).2.length ≤ t.length*a.length ∧
      ∀ q ∈ (schedule a test t E).2, q.length ≤ E.length ∧
        ∀ row ∈ q, row.length ≤ t.length ∧ ∀ c ∈ row, c ≤ a.length := by
  induction t generalizing E with
  | nil => simp [schedule]
  | cons i t ih =>
    let l := (candidates a test E i t).map Prod.snd
    have len : l.length = a.length := by simp [l,candidates]
    have rows (q : Matrix) (hq : q ∈ l) :
        q.length ≤ E.length ∧ ∀ row ∈ q, row.length ≤ t.length+1 ∧ ∀ c ∈ row, c ≤ a.length := by
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨l₀,ok⟩ := table_count a test (left test E i j) t
      exact ⟨l₀ ▸ List.length_filter_le _ _, fun row h =>
        ⟨Nat.le_succ_of_le (Nat.le_of_eq (ok row h).1),(ok row h).2⟩⟩
    rw [schedule,List.length_cons,Nat.succ_mul]
    dsimp only
    split
    · exact ⟨Nat.le_trans (Nat.le_of_eq len) (Nat.le_add_left ..),rows⟩
    · rename_i j _
      obtain ⟨num,ok⟩ := ih (left test E i j)
      constructor
      · change (l ++ _).length ≤ _
        rw [List.length_append,len]
        omega
      · intro q h
        rcases List.mem_append.mp h with hx|hx
        · exact rows q hx
        obtain ⟨sz,cap⟩ := ok q hx
        exact ⟨Nat.le_trans sz (List.length_filter_le _ _),fun u hu =>
          ⟨Nat.le_succ_of_le (cap u hu).1,(cap u hu).2⟩⟩

end ThinMatmul.Sampler.Greedy
