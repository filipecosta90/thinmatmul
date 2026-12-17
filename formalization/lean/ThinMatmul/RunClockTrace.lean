import ThinMatmul.RunClockSchedule

/-!
# A trace from any ranked history

Record both batches on each move, with the actual active lists
and the actual ranks. Each move visits each root at most once.
The projected trace supplies the inputs of the pooled count bounds.
-/
namespace ThinMatmul.RunClock
open PackedHistory
open ThinMatmul.Dyadic (Pair)
variable {s : Nat} {c : Counts}

structure Record (s : Nat) where
  batches : List Batch
  policy : Policy (Fin s) batches
  ranks : History batches
  distinct : (SingleRun.visits policy ranks).Nodup
  few : batches.length ≤ 2

def empty (s : Nat) : Record s := ⟨[],(),(),List.nodup_nil,Nat.zero_le _⟩

def record (w : State s c) (f : Rule) (i : Rank (f.Y c)) (j : Rank (f.Z c)) : Record s :=
  ⟨[f.Y c,f.Z c],(w.left f,fun _ => (w.right f, fun _ => ())), (i,j,()),by
    change (w.y ++ (w.z ++ [])).Nodup
    rw [List.append_nil]
    exact (List.nodup_append.mp (w.perm.symm.nodup (List.nodup_finRange _))).2.1,
    Nat.le_refl _⟩

namespace Config
variable (a : Config)

theorem count (p : Pair) (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n) (hp : p.Valid)
    (j : Bool) (c : Counts) :
    PackedPool.Rounded p.u (a.n+2*a.M) (2*a.n) j
      [(a.rule p j).Y c,(a.rule p j).Z c] := by
  intro b hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl <;> exact a.rounded p hn hm hp j _

def logs : (ps : List Pair) → {c : Counts} → State s c → History (a.batches ps c) →
    Pair → Bool → Record s
  | [],_,_,_,_,_ => empty s
  | p::ps,_,w,(i,j,r,t,v),q,u =>
      let f := a.rule p false
      let g := a.rule p true
      let w₀ := w.side (a.chooseZ p)
      let w₁ := (w₀.move f i j).turn
      if q = p then if u then record w₁ g r t else record w₀ f i j
      else logs ps ((w₁.move g r t).turn.side (a.chooseZ p)) v q u

theorem logs_ok (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (ps : List Pair) (w : State s c) (v : History (a.batches ps c)) (q : Pair)
    (hq : q.Valid) (u : Bool) :
    PackedPool.Rounded q.u (a.n+2*a.M) (2*a.n) u (a.logs ps w v q u).batches := by
  induction ps generalizing c with
  | nil => intro b hb; contradiction
  | cons p ps ih =>
    obtain ⟨i,j,r,t,v⟩ := v
    rw [logs]
    split
    · subst q
      cases u
      · exact a.count p hn hm hq false _
      · exact a.count p hn hm hq true _
    · exact ih _ v

def trace (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n)
    (ps : List Pair) (w : State s c) (v : History (a.batches ps c)) :
    SingleRun.Trace s a.n a.M where
  plan q u := (a.logs ps w v q u).batches
  data := {
    policy := fun q u => (a.logs ps w v q u).policy
    ranks := fun q u => (a.logs ps w v q u).ranks
    distinct := fun q _ u => (a.logs ps w v q u).distinct
    rounded := a.logs_ok hn hm ps w v }
  few q _ u := Nat.le_succ_of_le (a.logs ps w v q u).few

theorem recorded (ps : List Pair) (nd : ps.Nodup) (w : State s c)
    (v : History (a.batches ps c)) :
    (ps.flatMap (fun q => (a.logs ps w v q false).batches ++
      (a.logs ps w v q true).batches)) = a.batches ps c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨i,j,r,t,v⟩ := v
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    let w₀ := w.side (a.chooseZ p)
    let w₁ := (w₀.move (a.rule p false) i j).turn
    let w₂ := (w₁.move (a.rule p true) r t).turn.side (a.chooseZ p)
    rw [List.flatMap_cons]
    have eq : (ps.flatMap (fun q => (a.logs (p::ps) w (i,j,r,t,v) q false).batches ++
        (a.logs (p::ps) w (i,j,r,t,v) q true).batches)) =
        a.batches ps (a.advance p c) := by
      refine Eq.trans ?_ (ih nd w₂ v)
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro q hq
      have ne : q ≠ p := fun e => no (e ▸ hq)
      simp only [logs,ne,ite_false]
      rfl
    rw [eq]
    simp only [logs,ite_true]
    rfl

theorem trace_eq (hn : 4 ≤ a.n) (hm : a.M^2 ≤ a.n) (ps : List Pair)
    (nd : ps.Nodup) (w : State s c) (v : History (a.batches ps c)) :
    ps.flatMap (a.trace hn hm ps w v).pair = a.batches ps c :=
  a.recorded ps nd w v

end Config
end ThinMatmul.RunClock
