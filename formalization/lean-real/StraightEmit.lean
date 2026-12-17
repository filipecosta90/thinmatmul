import StraightNet

/-! Compile a plain register network into signed additions without
search. A register stores the address of its most recent assignment.
Each update appends one gate. Clearing a register takes no gate. -/
namespace ThinMatmul.Straight.Emit
open Transpose (put scatter Network)
open IntegerGates (Plain)
variable {I O R : Type} [DecidableEq R]

structure State (I R : Type) where
  gates : List (Gate I)
  addr : R → Wire I

def blank : State I R := ⟨[],fun _ => none⟩

def update (s : State I R) (i : R) (neg : Bool) (v : Wire I) : State I R :=
  ⟨s.gates ++ [(neg,s.addr i,v)],put s.addr i (some (.inr s.gates.length))⟩

def init (port : I → R) (s : State I R) (i : I) :=
  update s (port i) false (some (.inl i))

def issue (s : State I R) : Transpose.Gate Int R → State I R
  | .clear i => ⟨s.gates,put s.addr i none⟩
  | .scale _ _ => s
  | .add i j => update s i false (s.addr j)
  | .sub i j => update s i true (s.addr j)

def finish (P : Network Int I O) : State I P.Reg :=
  letI := P.eqReg
  let s := P.inputs.entries.foldl (init P.input) blank
  P.gates.foldl issue s

def lower (P : Network Int I O) : Add I O :=
  let s := finish P
  ⟨s.gates,fun o => s.addr (P.output o)⟩

variable {s : State I R} {x : Input I} {z : Input R}

def values (s : State I R) (x : Input I) := s.gates.foldl (step x) []
def Encodes (s : State I R) (x : Input I) (z : Input R) :=
  ∀ i, safe s.gates.length (s.addr i) ∧ read x (values s x) (s.addr i) = z i

theorem update_spec (h : Encodes s x z) (i : R) (neg : Bool) (v : Wire I) :
    Encodes (update s i neg v) x (put z i
      (if neg then z i-read x (values s x) v else z i+read x (values s x) v)) := by
  have len : (values s x).length = s.gates.length := by simp [values,step_length]
  intro j
  simp only [update,put,List.length_append,List.length_cons,List.length_nil]
  by_cases same : j = i
  · subst j
    simp only [ite_true,safe,Nat.lt_succ_self,true_and]
    simp only [values,List.foldl_append,List.foldl_cons,List.foldl_nil,step,read]
    change ((values s x ++ [_])[s.gates.length]?).getD 0 = _
    rw [List.getElem?_append_right (Nat.le_of_eq len),len,Nat.sub_self]
    simpa only [List.getElem?_cons_zero,Option.getD_some] using!
      congrArg (fun a => if neg then a-read x (values s x) v else a+read x (values s x) v)
        (h i).2
  · simp only [ite_eq_right same]
    have saved := (h j).1
    constructor
    · cases e : s.addr j with
      | none => trivial
      | some a =>
        cases a with
        | inl => trivial
        | inr k => rw [e] at saved; exact Nat.lt_succ_of_lt saved
    · simp only [values,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
      exact (read_keep x (values s x) _ _ (len.symm ▸ saved)).trans (h j).2

theorem load (port : I → R) (x : Input I) (l : List I) :
    let s := l.foldl (init port) blank
    s.gates.length = l.length ∧ Encodes s x (scatter port x l) := by
  induction l using snoc_ind with
  | nil => exact ⟨rfl,fun _ => ⟨trivial,rfl⟩⟩
  | snoc l i ih =>
    obtain ⟨len,ok⟩ := ih
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨by simp [init,update,len],?_⟩
    simpa only [scatter,List.foldl_append,List.foldl_cons,List.foldl_nil,read,
      Bool.false_eq_true,ite_false] using! update_spec ok (port i) false (some (.inl i))

theorem operate (h : Encodes s x z) (l : List (Transpose.Gate Int R)) (hl : Plain l) :
    let u := l.foldl issue s
    u.gates.length = s.gates.length+(l.map Transpose.Gate.cost).sum ∧
      Encodes u x (l.foldl Transpose.Gate.run z) := by
  induction l generalizing s z with
  | nil => exact ⟨rfl,h⟩
  | cons g l ih =>
    have step : (issue s g).gates.length = s.gates.length+g.cost ∧
        Encodes (issue s g) x (g.run z) := by
      cases g with
      | clear i =>
        refine ⟨rfl,fun j => ?_⟩
        by_cases e : j=i
        · subst j; simp [issue,put,safe,read,Transpose.Gate.run]
        · simp only [issue,put,e,ite_false,Transpose.Gate.run]; exact h j
      | scale c i => exact False.elim (hl c i List.mem_cons_self)
      | add i j =>
        refine ⟨by simp [issue,update,Transpose.Gate.cost],?_⟩
        simpa only [Bool.false_eq_true,ite_false,(h j).2] using! update_spec h i false (s.addr j)
      | sub i j =>
        refine ⟨by simp [issue,update,Transpose.Gate.cost],?_⟩
        simpa only [ite_true,(h j).2] using! update_spec h i true (s.addr j)
    obtain ⟨u,v⟩ := ih step.2 (fun c i m => hl c i (List.mem_cons_of_mem g m))
    exact ⟨by rw [List.foldl_cons,u,step.1,List.map_cons,List.sum_cons,Nat.add_assoc],v⟩

theorem lower_spec (P : Network Int I O) (hp : Plain P.gates) :
    (lower P).gates.length = P.cost ∧ (lower P).eval = P.eval := by
  letI := P.eqReg
  have h (x : Input I) := operate (load P.input x P.inputs.entries).2 P.gates hp
  constructor
  · exact (h (fun _ => 0)).1.trans (congrArg (· + _) (load P.input (fun _ => 0) P.inputs.entries).1)
  · exact funext fun x => funext fun o => ((h x).2 (P.output o)).2

end ThinMatmul.Straight.Emit
