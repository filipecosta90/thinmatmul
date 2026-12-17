import RamFlatCopies

/-! Measure calls to component outputs while constructing linked gate lists.
In addition to calls at leaves and parallel sites we charge every relabeling
map once per source or output. Moving a gate in a composition can access two
outputs in its prefix. The gate lists of subprograms are built once. -/
namespace ThinMatmul.WordRAM.Flat
open Straight Panel

structure Probe {I O : Type} (P : Straight.Add I O) (m : ℕ) where
  body : List (Gate I) × ℕ
  inspect : O → Wire I × ℕ
  gates : body.1 = P.gates
  output : ∀ x, (inspect x).1 = P.out x
  setup : body.2 ≤ 2*m*P.gates.length
  access : ∀ x, (inspect x).2 ≤ m

namespace Probe
open Straight.Add
variable {I O J L V : Type} {P : Straight.Add I O} {Q : Straight.Add O J} {m n : ℕ}

def leaf (P : Straight.Add I O) : Probe P 1 :=
  ⟨(P.gates,0),fun x => (P.out x,1),rfl,fun _ => rfl,Nat.zero_le _,fun _ => le_rfl⟩

def relax (p : Probe P m) (h : m ≤ n) : Probe P n :=
  ⟨p.body,p.inspect,p.gates,p.output,
    p.setup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h)),
    fun x => (p.access x).trans h⟩

def route (p : Probe P m) (f : I → L) (g : V → O) : Probe (P.route f g) (m+1) where
  body :=
    let v := p.body
    let h := Rename.rewire f v.1.length
    (v.1.map fun t => (t.1,h t.2.1,h t.2.2),v.2+2*v.1.length)
  inspect x :=
    let z := p.inspect (g x)
    (Rename.rewire f p.body.1.length z.1,z.2+1)
  gates := by simp only [p.gates,Straight.Add.route,Rename.relabel]
  output x := by simp only [p.gates,p.output,Straight.Add.route,Rename.relabel]
  setup := by
    simp only [p.gates,route_size]
    nlinarith only [p.setup]
  access x := Nat.succ_le_succ (p.access _)

def connect (p : Probe P m) : Wire O → Wire I × ℕ
  | none => (none,0)
  | some (.inl x) =>
    let w := p.inspect x
    (keep p.body.1.length w.1,w.2)
  | some (.inr j) => (some (.inr (p.body.1.length+j)),0)

theorem connect_ok (p : Probe P m) (w : Wire O) :
    (p.connect w).1 = link P.gates.length P.out w ∧ (p.connect w).2 ≤ m := by
  rcases w with _ | (x|x)
  · exact ⟨rfl,Nat.zero_le _⟩
  · exact ⟨by simp only [connect,link,p.gates,p.output],p.access _⟩
  · exact ⟨by simp only [connect,link,p.gates],Nat.zero_le _⟩

def transfer (p : Probe P m) : List (Gate O) → List (Gate I) × ℕ
  | [] => ([],0)
  | g::l =>
    let x := p.connect g.2.1
    let y := p.connect g.2.2
    let t := transfer p l
    ((g.1,x.1,y.1)::t.1,x.2+y.2+t.2)

theorem transfer_ok (p : Probe P m) (l : List (Gate O)) :
    (p.transfer l).1 = l.map (move P.gates.length P.out) ∧
    (p.transfer l).2 ≤ 2*m*l.length := by
  induction l with
  | nil => simp [transfer]
  | cons g l ih =>
    rw [transfer,List.map_cons,List.length_cons,mul_add,mul_one,add_comm (2*m*l.length)]
    obtain ⟨a,b⟩ := p.connect_ok g.2.1
    obtain ⟨c,d⟩ := p.connect_ok g.2.2
    exact ⟨by simp only [a,c,ih.1,move],Nat.add_le_add (by omega) ih.2⟩

def linkBody (p : Probe P m) (q : Probe Q n) :=
  let a := p.body
  let b := q.body
  let z := p.transfer b.1
  (a.1++z.1,a.2+b.2+z.2)

theorem link_ok (p : Probe P m) (q : Probe Q n) :
    (linkBody p q).1 = (P.tap Q).gates ∧
    (linkBody p q).2 ≤ 2*(m+n)*(P.tap Q).gates.length := by
  simp only [linkBody,p.gates,q.gates,tap_size]
  obtain ⟨eq,le⟩ := p.transfer_ok Q.gates
  exact ⟨by rw [eq];rfl,by
    nlinarith only [le,p.setup,q.setup,Nat.zero_le (n*P.gates.length)]⟩

def tail (p : Probe P m) (q : Probe Q n) (j : J) :=
  let a := q.inspect j
  let b := p.connect a.1
  (b.1,b.2+a.2)

theorem tail_ok (p : Probe P m) (q : Probe Q n) (j : J) :
    (p.tail q j).1 = (P.seq Q).out j ∧ (p.tail q j).2 ≤ m+n := by
  obtain ⟨eq,le⟩ := p.connect_ok (q.inspect j).1
  exact ⟨by unfold tail;dsimp only;rw [eq,q.output];rfl,Nat.add_le_add le (q.access j)⟩

def tap (p : Probe P m) (q : Probe Q n) : Probe (P.tap Q) (m+n) where
  body := p.linkBody q
  inspect
    | .inl x => let a := p.inspect x; (keep p.body.1.length a.1,a.2)
    | .inr j => p.tail q j
  gates := (p.link_ok q).1
  setup := (p.link_ok q).2
  output
    | .inl x => by simp only [p.gates,p.output];rfl
    | .inr j => (p.tail_ok q j).1
  access
    | .inl x => (p.access x).trans (Nat.le_add_right ..)
    | .inr j => (p.tail_ok q j).2

def seq (p : Probe P m) (q : Probe Q n) : Probe (P.seq Q) (m+n) :=
  ⟨p.linkBody q,p.tail q,(p.link_ok q).1,fun j => (p.tail_ok q j).1,
    (p.link_ok q).2,fun j => (p.tail_ok q j).2⟩

end Probe
end ThinMatmul.WordRAM.Flat

namespace ThinMatmul.WordRAM.Flat.Probe
open Straight Panel
variable {I O J : Type} {P : Straight.Add I O} {m : ℕ} [DecidableEq J]

theorem fixed (x : J × O) (l : List J) (n : ℕ) :
    Repeat.find (⟨P.gates,fun _ => P.out x.2⟩ : Straight.Add I O) n l x =
    Repeat.find P n l x := by
  induction l generalizing n with
  | nil => rfl
  | cons j l ih =>
    rw [Repeat.find,Repeat.find]
    split
    · rfl
    · rw [ih]

def duplicate (p : Probe P m) (s : Schedule J) : List (Gate (J × I)) × ℕ :=
  if s.size=0 then ([],0)
  else ((Repeat.copies (⟨p.body.1,P.out⟩ : Straight.Add I O) s.entries).1,p.body.2)

theorem duplicate_ok (p : Probe P m) (s : Schedule J) :
    (p.duplicate s).1 = (P.par s).gates ∧
    (p.duplicate s).2 ≤ 2*(m+1)*(P.par s).gates.length := by
  unfold duplicate
  split
  · rename_i h
    have nil : s.entries = [] := List.length_eq_zero_iff.mp h
    exact ⟨by rw [Straight.Add.par,nil];rfl,Nat.zero_le _⟩
  · rename_i h
    rw [Straight.Add.par_size]
    refine ⟨by rw [p.gates];exact Repeat.copies_ok P s.entries,p.setup.trans ?_⟩
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
      (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))

def par (p : Probe P m) (s : Schedule J) : Probe (P.par s) (m+1) where
  body := p.duplicate s
  inspect x :=
    let w := p.inspect x.2
    let A : Straight.Add I O := ⟨p.body.1,fun _ => w.1⟩
    ((Repeat.find A s.size s.entries x).1,w.2+1)
  gates := (p.duplicate_ok s).1
  output x := by
    simp only [p.output,p.gates,fixed]
    exact (Repeat.find_ok P s.entries x).1
  setup := (p.duplicate_ok s).2
  access x := Nat.succ_le_succ (p.access _)

end ThinMatmul.WordRAM.Flat.Probe
