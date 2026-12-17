import RationalStopWork

/-! All score queries for the first map are reads from finite tables.
Recover the original stored words with their multiplicities and the
entire stopped expansion, including the depth-zero exceptional case. -/
set_option autoImplicit false
namespace ThinMatmul.RationalStop.Integer
open WindowPower WeightedScan WeightedRows
variable {S : Type} [DecidableEq S]

abbrev Matrix (S : Type) := List (Key S × Answer)

structure Record (S : Type) where
  lo : ℕ
  hi : ℕ
  yes : Matrix S
  no : Matrix S

def Record.side (p : Record S) (flag : Bool) := if flag then p.yes else p.no

def prepare (s : Schedule S) (t : ℕ) (p : Panel S) : Record S :=
  ⟨p.lo,p.hi,table s t (p.scores true),table s t (p.scores false)⟩

def book (s : Schedule S) (t : ℕ) (ps : List (Panel S)) := ps.map (prepare s t)

omit [DecidableEq S] in
theorem book_ops (s : Schedule S) (t : ℕ) (ps : List (Panel S)) :
    ((book s t ps).map fun x => ops x.yes + ops x.no).sum = work s t ps := by
  simp only [book,work,tables,List.map_map,Function.comp_def,prepare]

def get (T : Matrix S) (w : List S) (i : ℕ) :=
  ScanCircuit.lookup (w,i) ⟨false,false,0⟩ T

theorem get_eq (s : Schedule S) (t : ℕ) (p : Panel S) (v : Bool)
    (w : List S) (i : ℕ) (le : w.length ≤ t) (hi : i ≤ w.length) :
    get ((prepare s t p).side v) w i = probe (p.scores v) w i := by
  cases v <;> exact read s t _ w i le hi

theorem mask_eq (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (b : Band S ℚ)
    (v : Bool) (w : List S) (i : ℕ) (le : w.length ≤ t) (hi : i ≤ w.length) :
    (get ((prepare s t (panel s γ n b)).side v) w i).keep =
      mask (Cutoff.score (b.z n) γ v) w i := by
  rw [get_eq s t _ _ _ _ le hi]
  exact (at_word s _ _ _ _).1

def filtered (s : Schedule S) (t : ℕ) (T : Matrix S) :=
  (words s.entries t).filter fun w => (get T w 0).high

theorem filtered_eq (s : Schedule S) (t : ℕ) (p : Panel S) (v : Bool) :
    filtered s t ((prepare s t p).side v) = accepted (p.scores v) s t := by
  apply List.filter_congr
  intro w hw
  rw [get_eq s t p v w 0 ((mem_words _ _ _).mp hw).1.le (Nat.zero_le _)]
  rfl

def rows (s : Schedule S) (t : ℕ) (records : List (Record S)) :=
  records.flatMap fun p => (List.range' p.lo (p.hi+1-p.lo)).flatMap fun j =>
    (filtered s t (p.side true) ++ filtered s t (p.side false)).map (Prod.mk j)

def hit (p : Record S) (j : ℕ) (w : List S) :=
  decide (p.lo ≤ j ∧ j ≤ p.hi) &&
    ((get (p.side true) w 0).high || (get (p.side false) w 0).high)

def check (t : ℕ) (records : List (Record S)) (j : ℕ) (z : Tuple S t) :=
  records.any fun p => hit p j (entries t z)

variable (s : Schedule S) (t : ℕ) (γ : ℚ) (n : ℕ) (bs : List (Band S ℚ))

def records := book s t (bs.map (panel s γ n))

theorem stored :
    rows s t (records s t γ n bs) = cacheList bs s t γ n := by
  rw [←cache_eq]
  simp only [rows,records,book,List.flatMap_map,filtered_eq,cache]
  rfl

theorem stops :
    check t (records s t γ n bs) = stop bs t γ n := by
  funext j z
  rw [←stop_eq s]
  have le := ((mem_words _ _ _).mp (covered s t z)).1.le
  simp only [check,records,book,List.any_map,Function.comp_def,hit,
    get_eq s t _ _ _ _ le (Nat.zero_le _),stopAt,Panel.mark,selects]
  rfl

universe u
variable {K : Type u} [Lean.Grind.CommRing K] {P : ℕ}

def plan (fs : List (Layer.Step K S P)) (t : ℕ) (T : List (Record S)) :=
  WindowPower.plan (base fs) t (check t T)

theorem checked_eq (fs : List (Layer.Step K S P)) :
    plan fs t (records s t γ n bs) = checked fs (bs.map real) t (γ:ℝ) n := by
  rw [plan,stops,checked,RationalStop.stops]

end ThinMatmul.RationalStop.Integer
