import ClockProgram

/-! Construct the three successive routes while retaining their actual
timing witnesses. All dependent casts only align proven equal shapes. -/
set_option maxHeartbeats 600000
set_option maxRecDepth 4200
namespace ThinMatmul.LiveCap.Computed
open MultiState PackedBranch PackedHistory ClockPlan
open RunClock (State Counts)
open ThinMatmul.Dyadic (Pair)
variable {I J : Type} {s n : ℕ} {F G : Shapes s} {j : Job} {jobs : List Job}

open ThinMatmul.Dyadic (level)
open ZeroTilt (pairs tags tag expected)
open SingleRun (mesh Trace)
open Adaptive (cfg)
open Population (ell r)
open PackedFourier (Ticket Chain trace live)
variable {m d k : ℕ} {z : Adaptive} {a : RunClock.Config} {c : Counts}
  {u v t : Edge} {b : List ℕ} {ls us vs : List (List ℕ)}

open ZeroTilt (Aligned Aligneds SizedTickets)

def Measured (z : Adaptive) (n : ℕ) (ts : List Ticket) (F G : Shapes m) :=
  {p : Chain m n ts F G // Timed z p ∧ Stamped z p}

def appendPath {ts us : List Ticket} {U V W : Shapes m}
    (p : Chain m n ts U V) (q : Chain m n us V W) (a : Timed z p ∧ Stamped z p) (b : Timed z q ∧ Stamped z q) :
    Measured z n (ts++us) U W := by
  match p with
  | .done => exact ⟨q,b⟩
  | .step π E g tail =>
    let t := appendPath tail q ⟨a.1.2,a.2.2⟩ b
    exact ⟨.step π E g t.val,⟨a.1.1,t.property.1⟩,a.2.1,t.property.2⟩

def append {ts us : List Ticket} {U V W : Shapes m}
    (p : Measured z n ts U V) (q : Measured z n us V W) :
    Measured z n (ts++us) U W :=
  appendPath p.val q.val p.property q.property

private abbrev Division (m a b c : ℕ) := ((Fin a ⊕ Fin b ⊕ Fin c) ≃ Fin m)

section
variable {a b c : ℕ}

private def split (e : Division m a b c) : Split m a (b+c) :=
  let f := (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv.symm).trans e
  ⟨f,f.symm,f.symm_apply_apply,f.apply_symm_apply⟩

private def remain (g : Shapes b) (h : Shapes c) : Shapes (b+c) :=
  fun u => Sum.elim g h (finSumFinEquiv.symm u)

private def together (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :=
  fun u => Sum.elim f (Sum.elim g h) (e.symm u)

private def rotate (e : Division m a b c) : Division m b c a :=
  ((Equiv.sumAssoc (Fin b) (Fin c) (Fin a)).symm.trans (Equiv.sumComm _ _)).trans e

private theorem split_eq (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :
    (split e).join f (remain g h) = together e f g h := by
  funext u
  simp only [Split.join,split,together,Equiv.symm_trans_apply]
  cases e.symm u with
  | inl i => rfl
  | inr i =>
    change Sum.elim g h (finSumFinEquiv.symm (finSumFinEquiv i)) = Sum.elim g h i
    rw [Equiv.symm_apply_apply]

private theorem rotate_eq (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :
    together (rotate e) g h f = together e f g h := by
  funext u
  simp only [together,rotate,Equiv.symm_trans_apply]
  rcases e.symm u with _|(_|_) <;> rfl

private theorem alive (e : Division m a b c) {f : Shapes a} {g : Shapes b} {h : Shapes c}
    (hf : live f) (hg : live g) (hh : live h) : live (together e f g h) := by
  intro u
  unfold together
  rcases e.symm u with i|(i|i)
  · exact hf i
  · exact hg i
  · exact hh i

private theorem identical (e : Division m a b c) (x : Shape) :
    together e (fun _ => x) (fun _ => x) (fun _ => x) = (fun _ => x) := by
  funext u
  unfold together
  rcases e.symm u with _|(_|_) <;> rfl



private structure Segment (z : Adaptive) (hn : 257 ≤ n) (e : Division m a b c)
    (u : Edge) (g : Shapes b) (h : Shapes c) where
  tasks : List Ticket
  toShapes : Shapes a
  nonempty : live toShapes
  aligned : Aligneds (logTrace hn z a) tasks
  width : SizedTickets n tasks
  chain : Measured z n tasks (together e (fun _ => rootX u.y u.z) g h)
    (together e toShapes g h)

private def segment (e : Division m a b c) (hn : 257 ≤ n) (top : u.h = n)
    (p : Road (cfg n z) (region n) u last)
    (hs : 0 < a) (g : Shapes b) (h : Shapes c) :
    Segment z hn e u g h := by
  have origin : pose (RunClock.start a) u = (fun _ => rootX u.y u.z) := by
    funext i
    simp [pose,RunClock.start]
  let v := assemble hn hs (logTrace hn z a) (split e) (remain g h)
    (mesh n).reverse p top.le (RunClock.start a)
    (fun _ h => List.mem_reverse.mp h) (logged hn _)
  refine ⟨v.tickets,v.endpoint,v.survives,v.follows,v.width,?_⟩
  rw [← split_eq,← split_eq,← origin]
  exact ⟨v.path,v.tested,v.stamp hn rfl⟩
end

def stampedPath (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Adaptive) :
    {v : ClockPlan.Realization (Adaptive.traces hn d z) // Timed z v.built.path ∧ Stamped z v.built.path} := by
  have ge : 257 ≤ n := by omega
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size ge).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  have h := SingleRun.partition (by omega : 8 ≤ n) nd
  let e : Division (2*d) (SingleRun.first n d) (SingleRun.second n d) (SingleRun.last n d) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [← Nat.add_assoc,h.total]))
  let v := plan ge z
  let u := v.1
  have top : u.h = n := v.2.property
  let p := v.2.val
  have root := u.right
  rw [top] at root
  let init := rootX u.y u.z
  let q := segment e ge top p h.pos (fun _ => init) (fun _ => init)
  let w := segment (rotate e) ge top p (h.pos.trans_le h.next) (fun _ => init) q.toShapes
  let x := segment (rotate (rotate e)) ge top p
    ((show 0 < d by omega).trans_le h.rest) q.toShapes w.toShapes
  let a : Measured z n q.tasks (fun _ => init)
      (together e q.toShapes (fun _ => init) (fun _ => init)) :=
    (congrArg (fun U => Measured z n q.tasks U
      (together e q.toShapes (fun _ => init) (fun _ => init))) (identical e init)).mp q.chain
  let b : Measured z n w.tasks (together e q.toShapes (fun _ => init) (fun _ => init))
      (together e q.toShapes w.toShapes (fun _ => init)) := by
    let t := w.chain
    simp only [rotate_eq] at t
    exact t
  let f : Measured z n x.tasks (together e q.toShapes w.toShapes (fun _ => init))
      (together e q.toShapes w.toShapes x.toShapes) := by
    let t := x.chain
    simp only [rotate_eq] at t
    exact t
  let all := append (append a b) f
  have hit : RunLoans.Tickets (Adaptive.traces hn d z) q.tasks w.tasks x.tasks :=
    ⟨q.aligned,w.aligned,x.aligned⟩
  refine ⟨⟨u.y,u.z,root,q.tasks,w.tasks,x.tasks,together e q.toShapes w.toShapes x.toShapes,
    hit,(q.width.append w.width).append x.width,hn,z.hm n,hd,hu,all.val,hit.trace,?_,
    alive e q.nonempty w.nonempty x.nonempty⟩,all.property⟩
  intro i
  change u.y+1+(u.z+1)-1 ≤ 2^n
  omega

def live_path (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : Adaptive) :
    {v : ClockPlan.Realization (Adaptive.traces hn d z) // Timed z v.built.path} :=
  let q := stampedPath hn hd hu z
  ⟨q.val,q.property.1⟩

end ThinMatmul.LiveCap.Computed
