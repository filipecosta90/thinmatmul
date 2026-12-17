import RamFlatSetup

/-! Tabulate the parallel copies of an addition program once. For
each prefix the gate list includes the old list, followed by one
relocated copy. Each requested output walks only the schedule and
looks up at most one output in the component template. -/
namespace ThinMatmul.WordRAM.Flat.Repeat
open Straight Panel
variable {I O J : Type} (P : Straight.Add I O)

def copies : List J → List (Gate (J × I)) × ℕ
  | [] => ([],0)
  | j::l =>
    let a := copies l
    let g := P.gates.map (Straight.Add.move a.1.length (fun i => some (.inl (j,i))))
    (a.1++g,a.2+(1+2*a.1.length+3*g.length))

variable [DecidableEq J]

def find (m : ℕ) : List J → J × O → Wire (J × I) × ℕ
  | [],_ => (none,1)
  | j::l,x =>
    let n := (m-1)*P.gates.length
    if x.1=j then
      (Straight.Add.link n (fun i => some (.inl (j,i))) (P.out x.2),1)
    else
      let r := find (m-1) l x
      (Straight.Add.keep n r.1,1+r.2)

theorem copies_ok (l : List J) : (copies P l).1 = (P.repeatOn l).gates := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [copies,ih,Straight.Add.repeatOn,Straight.Add.attach]

theorem find_ok (l : List J) (x : J × O) :
    (find P l.length l x).1 = (P.repeatOn l).out x ∧
    (find P l.length l x).2 ≤ l.length+1 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons j l ih =>
    simp only [find,Straight.Add.repeatOn,Straight.Add.attach,List.length_cons,
      Straight.Add.repeat_size,Nat.add_sub_cancel]
    split
    · exact ⟨rfl,by omega⟩
    · rw [ih.1]
      exact ⟨rfl,by omega⟩

def expand (s : Schedule J) : Straight.Add (J × I) (J × O) :=
  let body := (copies P s.entries).1
  let m := s.size
  ⟨body,fun w => (find P m s.entries w).1⟩

theorem expand_ok (s : Schedule J) : expand P s = P.par s := by
  rw [expand,copies_ok]
  exact congrArg (Straight.Add.mk _) (funext fun x => (find_ok P s.entries x).1)

theorem copies_bound (l : List J) :
    (copies P l).2 ≤ 4*l.length^2*(P.gates.length+1) := by
  induction l with
  | nil => simp [copies]
  | cons j l ih =>
    rw [copies]
    dsimp only
    rw [copies_ok,Straight.Add.repeat_size,List.length_map,List.length_cons]
    nlinarith [Nat.zero_le (l.length*P.gates.length)]

def cost (s : Schedule J) (requests : ℕ) :=
  s.size+(copies P s.entries).2+requests*(s.size+1)

theorem cost_bound {n requests : ℕ} (s : Schedule J) (small : s.size ≤ n)
    (gates : P.gates.length ≤ n) (calls : requests ≤ n) :
    cost P s requests ≤ 6*(n+1)^3 := by
  have a := (copies_bound P s.entries).trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left small 2)) (Nat.succ_le_succ gates))
  have b := Nat.mul_le_mul calls (Nat.succ_le_succ small)
  unfold cost
  nlinarith [Nat.zero_le (n^3)]

end ThinMatmul.WordRAM.Flat.Repeat
