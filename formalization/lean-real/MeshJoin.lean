import MeshInterface
/-! Rotate the three populations while keeping the same physical
array. Each pass receives the results computed by its predecessor. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5800
set_option cleanup.letToHave false
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch (Shapes batches Job Dots)
open PackedFourier (live)
open MultiState (Shape Split rootX Leg)
open Scale (Loan Route)
open Scale.Loan (trace)
open ClockPlan (Play)
variable {n d y r m : ℕ} {z : Leg → ℝ}

private abbrev Division (m a b c : ℕ) := ((Fin a ⊕ Fin b ⊕ Fin c) ≃ Fin m)

section
variable {a b c : ℕ}

private def divide (e : Division m a b c) : Split m a (b+c) :=
  let f := (Equiv.sumCongr (Equiv.refl (Fin a)) finSumFinEquiv.symm).trans e
  ⟨f,f.symm,f.symm_apply_apply,f.apply_symm_apply⟩

private def remain (g : Shapes b) (h : Shapes c) : Shapes (b+c) :=
  fun u => Sum.elim g h (finSumFinEquiv.symm u)

private def together (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :=
  fun u => Sum.elim f (Sum.elim g h) (e.symm u)

private def rotate (e : Division m a b c) : Division m b c a :=
  ((Equiv.sumAssoc (Fin b) (Fin c) (Fin a)).symm.trans (Equiv.sumComm _ _)).trans e

private theorem split_eq (e : Division m a b c) (f : Shapes a) (g : Shapes b) (h : Shapes c) :
    (divide e).join f (remain g h) = together e f g h := by
  funext u
  simp only [Split.join,divide,together,Equiv.symm_trans_apply]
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


private def run_first (step : Pass) (e : Division m a b c) (T : Table a n)
    (hn : 257 ≤ n) (hd : n*Population.r n*Population.ell n ≤ d) (hs : a ≤ 2*d)
    (ok : Stable z T) (g : Shapes b) (h : Shapes c)
    (L : Dots) (eL : L = principal n d a z)
    (jobs : List Job) (w : Input T y r jobs) :
    Σ (ts : List Loan) (f : Shapes a),
      {_p : Route m n ts (together e (fun _ => rootX y r) g h) (together e f g h) //
        live f ∧ Aligneds T d z ts ∧ trace ts = T.lists ∧ Permitted n d ts} := by
  let ⟨ts,f,q⟩ := step hn hd ok hs (divide e) (remain g h) L eL jobs w
  refine ⟨ts,f,?_,q.property⟩
  rw [←split_eq,←split_eq]
  exact q.val

end

def Used (n d s : ℕ) :=
  s = SingleRun.first n d ∨ s = SingleRun.second n d ∨ s = SingleRun.last n d

def combine (step : Pass) (a : Plays n d) (hn : 257 ≤ n) (hd : n*Population.r n*Population.ell n ≤ d)
    (nd : n ≤ d) (aa : Stable z a.a) (bb : Stable z a.b) (cc : Stable z a.c)
    (funds : ℕ → Dots) (ef : ∀ s, Used n d s → funds s = principal n d s z)
    (jobs : ℕ → List Job)
    (A : Input a.a y r (jobs (SingleRun.first n d))) (B : Input a.b y r (jobs (SingleRun.second n d))) (C : Input a.c y r (jobs (SingleRun.last n d))) :
    Σ (ts us vs : List Loan) (G : Shapes (2*d)),
      {_p : Route (2*d) n (ts++us++vs) (fun _ => rootX y r) G //
        Aligneds a.a d z ts ∧ Aligneds a.b d z us ∧ Aligneds a.c d z vs ∧
        trace (ts++us++vs) = a.lists ∧ live G ∧ Permitted n d (ts++us++vs)} := by
  have h := SingleRun.partition (by omega : 8 ≤ n) nd
  have bound := h.total
  let e : Division (2*d) (SingleRun.first n d) (SingleRun.second n d) (SingleRun.last n d) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [← Nat.add_assoc,h.total]))
  let ⟨ts,f,p⟩ := run_first step e a.a hn hd (by omega) aa
    (fun _ => rootX y r) (fun _ => rootX y r) _ (ef _ (.inl rfl)) _ A
  let ⟨us,g,q⟩ := run_first step (rotate e) a.b hn hd (by omega) bb
    (fun _ => rootX y r) f _ (ef _ (.inr (.inl rfl))) _ B
  let ⟨vs,k,u⟩ := run_first step (rotate (rotate e)) a.c hn hd (by omega) cc
    f g _ (ef _ (.inr (.inr rfl))) _ C
  refine ⟨ts,us,vs,together e f g k,?_,p.property.2.1,q.property.2.1,u.property.2.1,
    ?_,alive e p.property.1 q.property.1 u.property.1,
    (p.property.2.2.2.append q.property.2.2.2).append u.property.2.2.2⟩
  · have j := p.val
    have l := q.val
    have t := u.val
    rw [identical] at j
    rw [rotate_eq,rotate_eq] at l
    simp only [rotate_eq] at t
    exact cat (cat j l) t
  · change ((ts++us++vs).map fun t => batches t.blocks) = _
    rw [List.map_append,List.map_append]
    change trace ts ++ trace us ++ trace vs = _
    rw [p.property.2.2.1,q.property.2.2.1,u.property.2.2.1]; rfl

end ThinMatmul.Aspect.Splits.Mesh
