import StraightTileCode
import StraightAdjoint

namespace ThinMatmul.Straight.Add
variable {I J O R : Type}

def load (g : O → Option I) : Add I O := ⟨[],fun o => (g o).map Sum.inl⟩
theorem load_eval (g : O → Option I) (x : Input I) (o : O) :
    (load g).eval x o = ((g o).map x).getD 0 := by
  simp only [load,eval]
  cases g o <;> rfl

def send (g : O → I) : Add I O := ⟨[],fun o => some (.inl (g o))⟩
theorem send_eval (g : O → I) (x : Input I) (o : O) :
    (send g).eval x o = x (g o) := rfl

def trim (P : Add I O) (f : J → Option O) : Add I J := ⟨P.gates,fun j => (f j).bind P.out⟩
theorem trim_eval (P : Add I O) (f : J → Option O) (x : Input I) (j : J) :
    (P.trim f).eval x j = ((f j).map (P.eval x)).getD 0 := by
  simp only [trim,eval]
  cases f j <;> rfl

def select (P : Add I O) (f : J → O) : Add I J := ⟨P.gates,P.out ∘ f⟩
theorem select_eval (P : Add I O) (f : J → O) (x : Input I) (j : J) :
    (P.select f).eval x j = P.eval x (f j) := rfl

def pair (P : Add I O) (Q : Add I J) := P.attach Q (fun i => some (.inl i))
@[simp] theorem pair_size (P : Add I O) (Q : Add I J) :
    (P.pair Q).gates.length = P.gates.length+Q.gates.length := P.attach_size ..
theorem pair_eval (P : Add I O) (Q : Add I J) (x : Input I) (j : O ⊕ J) :
    (P.pair Q).eval x j = Sum.elim (P.eval x) (Q.eval x) j := P.attach_eval ..

def two (minus : Bool) : Add (Unit ⊕ Unit) Unit :=
  ⟨[(minus,some (.inl (.inl ())),some (.inl (.inr ())))],fun _ => some (.inr 0)⟩
theorem two_eval (minus : Bool) (x : Input (Unit ⊕ Unit)) :
    (two minus).eval x () =
      if minus then x (.inl ()) - x (.inr ()) else x (.inl ()) + x (.inr ()) := by
  simp [two,step,read,eval]

def diff (minus : Bool) (P Q : Add I Unit) := (P.pair Q).seq (two minus)
theorem diff_eval (minus : Bool) (P Q : Add I Unit) (x : Input I) :
    (diff minus P Q).eval x () =
      if minus then P.eval x () - Q.eval x () else P.eval x () + Q.eval x () := by
  simp only [diff,seq_eval,two_eval,pair_eval,Sum.elim_inl,Sum.elim_inr]

@[simp] theorem diff_size (minus : Bool) (P Q : Add I Unit) :
    (diff minus P Q).gates.length = P.gates.length + Q.gates.length + 1 := by
  rw [diff,seq_size,pair_size]
  rfl

section
variable [DecidableEq J]
def collect (F : J → Add I O) : List J → Add I (J × O)
  | [] => ⟨[],fun _ => none⟩
  | j::l => ((collect F l).pair (F j)).select (fun p => if p.1 = j then .inr p.2 else .inl p)

theorem collect_eval (F : J → Add I O) (l : List J) (x : Input I) (j : J) (h : j ∈ l) (o : O) :
    (collect F l).eval x (j,o) = (F j).eval x o := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    rw [collect,select_eval,pair_eval]
    by_cases e : j = i
    · subst i; simp
    simp only [ite_eq_right e,Sum.elim_inl,ih ((List.mem_cons.mp h).resolve_left e)]

theorem collect_bound (F : J → Add I O) (l : List J) (n : J → Nat)
    (h : ∀ i ∈ l, (F i).gates.length ≤ n i) :
    (collect F l).gates.length ≤ (l.map n).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons j l ih =>
    simp only [collect,select,pair_size,List.map_cons,List.sum_cons]
    rw [Nat.add_comm]
    exact Nat.add_le_add (h j List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

theorem collect_size (F : J → Add I O) (l : List J) (n : Nat)
    (h : ∀ i ∈ l, (F i).gates.length ≤ n) :
    (collect F l).gates.length ≤ l.length*n := by
  simpa only [List.map_const',List.sum_replicate_nat] using collect_bound F l (fun _ => n) h

end
@[simp] theorem trim_size (P : Add I O) (f : J → Option O) :
    (P.trim f).gates.length = P.gates.length := rfl
@[simp] theorem select_size (P : Add I O) (f : J → O) :
    (P.select f).gates.length = P.gates.length := rfl
@[simp] theorem send_size (g : O → I) : (send g).gates.length = 0 := rfl
@[simp] theorem load_size (g : O → Option I) : (load g).gates.length = 0 := rfl

end ThinMatmul.Straight.Add
