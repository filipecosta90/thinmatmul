import ZeroTiltLayout
import ThinMatmul.PackedFourierTarget
import ThinMatmul.ClockFork

/-!
# From the clock to the three packed runs

Cut the chronological list at the preassigned group and block
boundaries. Root permutations are carried from one cut to the next.
A single split of the root set then permits all three chains to be
concatenated while leaving the other two populations unchanged.
-/
namespace ThinMatmul.ZeroTilt
open PackedBranch (Job Shapes Layouts pools batches)
open PackedFourier (Ticket Chain live trace)
open SingleRun (Trace Three mesh)
open ThinMatmul.Dyadic (Pair level)
open Population (ell)
open MultiState (Shape Split rootX)
open ClockPlan (Play)
noncomputable section
variable {s n d y z m t : ℕ} {jobs : List Job} {A B : List Shape}

private theorem blocks (T : Trace s n 0) (ls : List (List ℕ))
    (h : Play jobs A B) (e : jobs.map tag = ls.flatMap (tags T))
    (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ (G : Shapes s) (bs : List (List Job)), (List.ofFn G).Perm B ∧
      bs.flatten = jobs ∧
      Nonempty (Layouts s bs
        (ls.map fun l i => PackedPool.blockHistory (moves T i) (level n) l) F G) := by
  induction ls generalizing jobs A F with
  | nil =>
    have eq : jobs = [] := List.map_eq_nil_iff.mp e
    subst jobs
    cases h with
    | nil q => exact ⟨F,[],p.trans q,rfl,⟨.done⟩⟩
  | cons l ls ih =>
    rw [List.flatMap_cons] at e
    obtain ⟨u,v,rfl,eu,ev⟩ := List.map_eq_append_iff.mp e
    obtain ⟨C,h₁,h₂⟩ := h.cut
    obtain ⟨G,r,⟨w⟩⟩ := h₁.fork F p
    obtain ⟨H,bs,perm,rfl,⟨tail⟩⟩ := ih h₂ ev G r
    exact ⟨H,u::bs,perm,rfl,⟨.step w (block_same T l u eu) tail⟩⟩

theorem layout (T : Trace s n 0) (bands : List ℕ)
    (h : Play jobs A B) (e : jobs.map tag = tags T bands)
    (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ (G : Shapes s) (bs : List (List Job)), (List.ofFn G).Perm B ∧
      batches bs = T.group bands ∧ bs.flatten = jobs ∧
      Nonempty (Layouts s bs (pools (moves T) (level n) (ell n) bands) F G) := by
  have et : jobs.map tag =
      (BlockVariance.parts (ell n ^ 2) bands).reverse.flatMap (tags T) := by
    rw [tags_merge,BlockVariance.parts_flat (Nat.pow_pos (Population.ell_pos _)),e]
  obtain ⟨G,bs,perm,rfl,q⟩ := blocks T _ h et F p
  refine ⟨G,bs,perm,?_,rfl,q⟩
  have r := tags_batches T bands e
  rw [List.flatten_eq_flatMap,List.map_flatMap] at r
  exact r

private theorem groups (T : Trace s n 0) (hn : 257 ≤ n) (hs : 0 < s)
    (π : Split m s t) (E : Shapes t)
    (ls : List (List ℕ)) (ok : ∀ l ∈ ls, l ∈ mesh n)
    (h : Play jobs A B) (e : jobs.map tag = ls.flatMap (tags T))
    (bound : ∀ j ∈ jobs, ClockPlan.Sized (2*2^n) j ∧ j.p+3 ≤ n^2)
    (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ (ts : List Ticket) (G : Shapes s), (List.ofFn G).Perm B ∧
      List.Forall₂ (Aligned T) ls ts ∧ trace ts = ls.map T.group ∧
      SizedTickets n ts ∧ Nonempty (Chain m n ts (π.join F E) (π.join G E)) := by
  induction ls generalizing jobs A F with
  | nil =>
    have eq : jobs = [] := List.map_eq_nil_iff.mp e
    subst jobs
    cases h with
    | nil q => exact ⟨[],F,p.trans q,.nil,rfl,by simp [SizedTickets],⟨.done⟩⟩
  | cons l ls ih =>
    rw [List.flatMap_cons] at e
    obtain ⟨u,v,rfl,eu,ev⟩ := List.map_eq_append_iff.mp e
    obtain ⟨C,h₁,h₂⟩ := h.cut
    obtain ⟨G,bs,r,eq,flat,⟨w⟩⟩ := layout T l h₁ eu F p
    obtain ⟨H,J,perm,same,tr,st,⟨tail⟩⟩ :=
      ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)) h₂ ev (fun j k => bound j (List.mem_append_right _ k)) G r
    let g := PackedBranch.reserved (n := n) (M := 0) (by omega) (by simp) (prescribed T)
      hs (Population.level_ell n).1 (SingleRun.room_ell hn)
      (Population.ell_lower n) (ok l List.mem_cons_self) w
    refine ⟨⟨s,bs⟩::H,J,perm,.cons ⟨rfl,eq,F,G,⟨w⟩⟩ same,?_,?_,⟨.step π E g tail⟩⟩
    · change batches bs :: trace H = T.group l :: _
      rw [eq,tr]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · intro block hb j hj
        exact bound _ (List.mem_append_left _ (flat ▸ List.mem_flatten.mpr ⟨block,hb,hj⟩))
      · exact st t ht

/-- The two tags at a dyadic pair record the incoming alphabet even
when a batch has no active roots. -/
theorem tag_size (T : Trace s n 0) (hn : 257 ≤ n)
    (e : jobs.map tag = (Dyadic.schedule (level n) n).reverse.flatMap (expected T))
    (j : Job) (hj : j ∈ jobs) : j.p+3 ≤ n^2 := by
  have mem := List.mem_map_of_mem (f:=tag) hj
  rw [e] at mem
  obtain ⟨q,hq,m⟩ := List.mem_flatMap.mp mem
  have ne : j.p+1 ≤ 2*q.u := by
    rcases List.mem_append.mp m with h|h <;>
      obtain ⟨b,_,eq⟩ := List.mem_map.mp h <;>
      obtain ⟨_,num⟩ := Prod.mk.inj eq <;> omega
  have u := (Dyadic.ordered _ _).2 q (List.mem_reverse.mp hq)
  have v : Dyadic.visits n (level n) ≤ Population.r n :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)
  have r := (Population.mesh_size hn).2.1
  have sq : 5*n ≤ n^2 := by rw [pow_two]; exact Nat.mul_le_mul_right n (by omega)
  omega

theorem one_run (T : Trace s n 0) (hn : 257 ≤ n) (hs : 0 < s)
    (π : Split m s t) (E : Shapes t) (h : FromRoot T y z) :
    ∃ (ts : List Ticket) (G : Shapes s), live G ∧ Aligneds T ts ∧ trace ts = T.lists ∧
      SizedTickets n ts ∧ Nonempty (Chain m n ts (π.join (fun _ => rootX y z) E) (π.join G E)) := by
  obtain ⟨jobs,B,p,unit,bound,e⟩ := h
  have sized := tag_size T hn e
  rw [← tags_full T hn] at e
  obtain ⟨ts,G,perm,same,tr,c⟩ := groups T hn hs π E (mesh n).reverse
    (fun _ h => List.mem_reverse.mp h) p e (fun j hj => ⟨bound j hj,sized j hj⟩)
    (fun _ => rootX y z) (by rw [List.ofFn_const])
  refine ⟨ts,G,?_,same,tr,c⟩
  intro i
  obtain ⟨x,y,z⟩ := unit _ (perm.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simp [x,y,z]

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

private theorem run_first (e : Division m a b c) (T : Trace a n 0) (hn : 257 ≤ n)
    (hs : 0 < a) (g : Shapes b) (h : Shapes c) (w : FromRoot T y z) :
    ∃ (ts : List Ticket) (f : Shapes a), live f ∧ Aligneds T ts ∧ trace ts = T.lists ∧
      SizedTickets n ts ∧ Nonempty (Chain m n ts (together e (fun _ => rootX y z) g h) (together e f g h)) := by
  obtain ⟨ts,f,v,p,r,q⟩ := one_run T hn hs (split e) (remain g h) w
  rw [split_eq,split_eq] at q
  exact ⟨ts,f,v,p,r,q⟩

end

theorem chain (a : Three n d 0) (hn : 257 ≤ n) (hd : n ≤ d)
    (A : FromRoot a.a y z) (B : FromRoot a.b y z) (C : FromRoot a.c y z) :
    ∃ (ts us vs : List Ticket) (G : Shapes (2*d)),
      Aligneds a.a ts ∧ Aligneds a.b us ∧ Aligneds a.c vs ∧
      trace (ts++us++vs) = a.lists ∧ live G ∧
      SizedTickets n (ts++us++vs) ∧ Nonempty (Chain (2*d) n (ts++us++vs) (fun _ => rootX y z) G) := by
  have h := SingleRun.partition (by omega : 8 ≤ n) hd
  let e : Division (2*d) (SingleRun.first n d) (SingleRun.second n d) (SingleRun.last n d) :=
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
      (finCongr (by rw [← Nat.add_assoc,h.total]))
  obtain ⟨ts,f,vf,af,tf,sf,p⟩ := run_first e a.a hn h.pos
    (fun _ => rootX y z) (fun _ => rootX y z) A
  obtain ⟨us,g,vg,ag,tg,sg,q⟩ := run_first (rotate e) a.b hn (h.pos.trans_le h.next)
    (fun _ => rootX y z) f B
  obtain ⟨vs,k,vk,ak,tk,sk,r⟩ := run_first (rotate (rotate e)) a.c hn
    ((show 0 < d by omega).trans_le h.rest) f g C
  rw [identical] at p
  rw [rotate_eq,rotate_eq] at q
  simp only [rotate_eq] at r
  refine ⟨ts,us,vs,together e f g k,af,ag,ak,?_,alive e vf vg vk,(sf.append sg).append sk,?_⟩
  · change ((ts++us++vs).map fun t => batches t.blocks) = _
    rw [List.map_append,List.map_append]
    change trace ts ++ trace us ++ trace vs = _
    rw [tf,tg,tk]; rfl
  · obtain ⟨p⟩ := p
    obtain ⟨q⟩ := q
    obtain ⟨r⟩ := r
    exact ⟨(p.append q).append r⟩

end
end ThinMatmul.ZeroTilt
