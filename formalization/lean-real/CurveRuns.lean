import CurveRoute

/-! Put the three independent populations in one physical array. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open PackedBranch (Shapes batches)
open PackedFourier (live)
open MultiState (Shape Split rootX Leg)
open Scale (Loan Route)
open Scale.Loan (trace)
noncomputable section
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

private theorem run_first (e : Division m a b c) (T : Table a n) (hn : 257 ≤ n)
    (hd : n*Population.r n*Population.ell n ≤ d) (hs : a ≤ 2*d)
    (ok : Stable z T) (g : Shapes b) (h : Shapes c) (w : FromRoot T y r) :
    ∃ (ts : List Loan) (f : Shapes a), live f ∧ Aligneds T d z ts ∧ trace ts = T.lists ∧
      Permitted n d ts ∧ Nonempty (Route m n ts (together e (fun _ => rootX y r) g h)
        (together e f g h)) := by
  obtain ⟨ts,f,v,p,u,q⟩ := one_run hn hd ok hs (divide e) (remain g h) w
  rw [split_eq,split_eq] at q
  exact ⟨ts,f,v,p,u,q⟩

end

theorem route (a : Plays n d) (hn : 257 ≤ n) (hd : n*Population.r n*Population.ell n ≤ d)
    (nd : n ≤ d) (aa : Stable z a.a) (bb : Stable z a.b) (cc : Stable z a.c)
    (A : FromRoot a.a y r) (B : FromRoot a.b y r) (C : FromRoot a.c y r) :
    ∃ (ts us vs : List Loan) (G : Shapes (2*d)),
      Aligneds a.a d z ts ∧ Aligneds a.b d z us ∧ Aligneds a.c d z vs ∧
      trace (ts++us++vs) = a.lists ∧ live G ∧
      Permitted n d (ts++us++vs) ∧
      Nonempty (Route (2*d) n (ts++us++vs) (fun _ => rootX y r) G) := by
  have h := SingleRun.partition (by omega : 8 ≤ n) nd
  have bound := h.total
  let e : Division (2*d) (SingleRun.first n d) (SingleRun.second n d) (SingleRun.last n d) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [← Nat.add_assoc,h.total]))
  obtain ⟨ts,f,vf,af,tf,sf,p⟩ := run_first e a.a hn hd (by omega) aa
    (fun _ => rootX y r) (fun _ => rootX y r) A
  obtain ⟨us,g,vg,ag,tg,sg,q⟩ := run_first (rotate e) a.b hn hd (by omega) bb
    (fun _ => rootX y r) f B
  obtain ⟨vs,k,vk,ak,tk,sk,u⟩ := run_first (rotate (rotate e)) a.c hn hd
    (by omega) cc f g C
  rw [identical] at p
  rw [rotate_eq,rotate_eq] at q
  simp only [rotate_eq] at u
  refine ⟨ts,us,vs,together e f g k,af,ag,ak,?_,alive e vf vg vk,(sf.append sg).append sk,?_⟩
  · change ((ts++us++vs).map fun t => batches t.blocks) = _
    rw [List.map_append,List.map_append]
    change trace ts ++ trace us ++ trace vs = _
    rw [tf,tg,tk]; rfl
  · obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    obtain ⟨u⟩ := u
    exact ⟨(p.append q).append u⟩

end
end ThinMatmul.Aspect.Splits
