import StraightRename

/-! Link signed straight-line programs. Tail inputs may access any input
or prefix output. Out-of-range references stay zero when linking. -/
namespace ThinMatmul.Straight.Add
variable {I J L O R V : Type}

def keep (n : Nat) : Wire I → Wire I
  | some (.inr j) => if j < n then some (.inr j) else none
  | w => w

def link (n : Nat) (f : J → Wire I) : Wire J → Wire I
  | none => none
  | some (.inl j) => keep n (f j)
  | some (.inr j) => some (.inr (n+j))

theorem read_keep (x : Input I) (s t : List Int) (w : Wire I) :
    read x (s++t) (keep s.length w) = read x s w := by
  rcases w with _|(_|j)
  · rfl
  · rfl
  · rw [keep]
    split
    · rename_i ok
      simp only [read,List.getElem?_append_left ok]
    · rename_i out
      simp only [read,List.getElem?_eq_none (Nat.le_of_not_gt out)]
      rfl

theorem read_link (x : Input I) (s t : List Int) (f : J → Wire I) (w : Wire J) :
    read x (s++t) (link s.length f w) = read (fun j => read x s (f j)) t w := by
  rcases w with _|(j|j)
  · rfl
  · exact read_keep x s t _
  · simp only [link,read,List.getElem?_append_right (Nat.le_add_right s.length j),
      Nat.add_sub_cancel_left]

def move (n : Nat) (f : J → Wire I) (g : Gate J) : Gate I :=
  (g.1,link n f g.2.1,link n f g.2.2)

theorem move_fold (x : Input I) (s t : List Int) (f : J → Wire I) (g : List (Gate J)) :
    (g.map (move s.length f)).foldl (step x) (s++t) =
      s ++ g.foldl (step (fun j => read x s (f j))) t := by
  induction g generalizing t with
  | nil => rfl
  | cons a g ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    simp only [step,move,read_link,List.append_assoc]
    exact ih _

def route (P : Add I O) (u : I → L) (v : R → O) : Add L R := Rename.relabel P u v

@[simp] theorem route_size (P : Add I O) (u : I → L) (v : R → O) :
    (P.route u v).gates.length = P.gates.length := List.length_map _

theorem route_eval (P : Add I O) (u : I → L) (v : R → O) (x : Input L) (j : R) :
    (P.route u v).eval x j = P.eval (x ∘ u) (v j) := Rename.eval_relabel ..

def attach (P : Add I O) (Q : Add J V) (feed : J → Wire I) : Add I (O ⊕ V) :=
  ⟨P.gates ++ Q.gates.map (move P.gates.length feed),
    Sum.elim (fun i => keep P.gates.length (P.out i))
      (fun j => link P.gates.length feed (Q.out j))⟩

@[simp] theorem attach_size (P : Add I O) (Q : Add J V) (f : J → Wire I) :
    (P.attach Q f).gates.length = P.gates.length+Q.gates.length := by simp [attach]

theorem attach_eval (P : Add I O) (Q : Add J V) (f : J → Wire I) (x : Input I) (j : O ⊕ V) :
    (P.attach Q f).eval x j = Sum.elim (P.eval x)
      (Q.eval (fun i => read x (P.gates.foldl (step x) []) (f i))) j := by
  let s := P.gates.foldl (step x) []
  have h : s.length = P.gates.length := by simp [s,step_length]
  have eq := move_fold x s [] f Q.gates
  rw [h,List.append_nil] at eq
  simp only [eval,attach,List.foldl_append]
  rw [eq,← h]
  cases j with
  | inl o => exact read_keep ..
  | inr v => exact read_link ..

def tap (P : Add I O) (Q : Add O J) : Add I (O ⊕ J) := P.attach Q P.out

@[simp] theorem tap_size (P : Add I O) (Q : Add O J) :
    (P.tap Q).gates.length = P.gates.length+Q.gates.length := P.attach_size ..

theorem tap_eval (P : Add I O) (Q : Add O J) (x : Input I) (j : O ⊕ J) :
    (P.tap Q).eval x j = Sum.elim (P.eval x) (Q.eval (P.eval x)) j :=
  P.attach_eval Q P.out x j

def seq (P : Add I O) (Q : Add O J) : Add I J :=
  ⟨(P.tap Q).gates,fun j => (P.tap Q).out (.inr j)⟩

@[simp] theorem seq_size (P : Add I O) (Q : Add O J) :
    (P.seq Q).gates.length = P.gates.length+Q.gates.length := P.tap_size Q

theorem seq_eval (P : Add I O) (Q : Add O J) (x : Input I) (j : J) :
    (P.seq Q).eval x j = Q.eval (P.eval x) j := P.tap_eval Q x (.inr j)

section Parallel
variable [DecidableEq J] (P : Add I O)

def repeatOn : List J → Add (J × I) (J × O)
  | [] => ⟨[],fun _ => none⟩
  | j::l =>
    let V := (repeatOn l).attach P (fun i => some (.inl (j,i)))
    ⟨V.gates, fun x => V.out (if x.1 = j then .inr x.2 else .inl x)⟩

theorem repeat_size (l : List J) :
    (P.repeatOn l).gates.length = l.length*P.gates.length := by
  induction l with
  | nil => simp [repeatOn]
  | cons j l ih =>
    simp only [repeatOn,attach_size,ih,List.length_cons,Nat.succ_mul]

theorem repeat_eval (l : List J) (x : Input (J × I)) (j : J × O) (h : j.1 ∈ l) :
    (P.repeatOn l).eval x j = P.eval (fun i => x (j.1,i)) j.2 := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    change ((P.repeatOn l).attach P (fun i => some (.inl (a,i)))).eval x
      (if j.1 = a then .inr j.2 else .inl j) = _
    rw [attach_eval]
    split
    · rename_i h
      subst a
      rfl
    · exact ih ((List.mem_cons.mp h).resolve_left ‹_›)

def par (s : Schedule J) := P.repeatOn s.entries

@[simp] theorem par_size (s : Schedule J) :
    (P.par s).gates.length = s.size*P.gates.length := P.repeat_size _

theorem par_eval (s : Schedule J) (x : Input (J × I)) (j : J × O) :
    (P.par s).eval x j = P.eval (fun i => x (j.1,i)) j.2 := P.repeat_eval _ x j (s.covers _)

end Parallel
end ThinMatmul.Straight.Add
