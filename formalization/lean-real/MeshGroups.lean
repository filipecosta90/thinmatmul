import MeshCut

/-! Divide a chronological job list into contiguous loan periods.
There are exactly two jobs per dyadic pair, so the split points are
determined by the mesh alone. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch
open MultiState (Split Shape Leg)
open ClockPlan (Play)
open Scale (Loan Route)
open Scale.Loan (trace)
open SingleRun (mesh)
open Population (r ell)
variable {s n m t d : ℕ} {j : Job} {F G : Shapes s} {jobs : List Job} {V : Dots}
  {z : Leg → ℝ} {T : Table s n} {u : List ℕ} {ls : List (List ℕ)}

def count (n : ℕ) (b : List ℕ) := (Table.part n b).length * 2

theorem count_eq (T : Table s n) (b : List ℕ) :
    count n b = (T.line (Table.part n b)).length := by
  unfold count Table.line
  rw [← List.length_reverse]
  generalize (Table.part n b).reverse = l
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,ih]
    rw [show (T.tag q).length = 2 by rfl,Nat.add_comm]

theorem slice (e : jobs.map receipt =
    (u::ls).flatMap (fun b => T.line (Table.part n b))) :
    (jobs.take (count n u)).map receipt = T.line (Table.part n u) ∧
    (jobs.drop (count n u)).map receipt = ls.flatMap (fun b => T.line (Table.part n b)) := by
  rw [List.flatMap_cons] at e
  rw [List.map_take,List.map_drop,e,count_eq T u]
  simp

theorem period (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d)
    (ok : Stable z T) (hs : s ≤ 2*d) (eq : V = principal n d s z)
    (hu : u ∈ mesh n) (e : jobs.map receipt = T.line (Table.part n u)) :
    Ready n jobs V ∧ Aligned T d z u ⟨s,singles jobs,V⟩ ∧
    batches (singles jobs) = T.group u ∧
    (∀ l ∈ singles jobs, ∀ j ∈ l, sane n (2*d) j) := by
  subst V
  obtain ⟨a,b,g⟩ := interval hn hu
  have cap := bounds e (fun q m => by
    rw [←g]; exact List.mem_append_left _ (List.mem_append_right _ m))
  have fit : Ready n jobs (principal n d s z) := by
    apply ready hn cap
    intro i
    rw [line_eq T e,principal]
    apply Nat.pow_le_pow_right (by decide)
    simpa only [idx_axis] using reserve ok.law hn hd ok.balanced (axis i) (ok.floor _) hu
  refine ⟨fit,⟨hu,jobs,e,fit,rfl⟩,(single_eq _).trans (line_eq T e),?_⟩
  intro block hblock j hj
  obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hblock
  obtain rfl := List.mem_singleton.mp hj
  exact ⟨(cap _ hj').1,(cap _ hj').2.trans hs⟩

def Clean : {ts : List Loan} → {F G : Shapes m} → Route m n ts F G → Prop
  | _,_,_,.done => True
  | _,_,_,.step _ _ g tail => NoSort g ∧ Clean tail

def Answer (π : Split m s t) (E : Shapes t) (T : Table s n) (d : ℕ)
    (z : Leg → ℝ) (ls : List (List ℕ)) (jobs : List Job) (F : Shapes s) :=
  Σ ts : List Loan, Σ G : Shapes s,
    {p : Route m n ts (π.join F E) (π.join G E) // Clean p ∧ Completed jobs F G ∧
      List.Forall₂ (Aligned T d z) ls ts ∧ trace ts = ls.map T.group ∧ Permitted n d ts}

def groups (hn : 257 ≤ n) (hd : n*r n*ell n ≤ d) (ok : Stable z T) (hs : s ≤ 2*d)
    (π : Split m s t) (E : Shapes t) (L : Dots) (eq : L = principal n d s z)
    (ls : List (List ℕ)) (good : ∀ l ∈ ls, l ∈ mesh n) (jobs : List Job) (F : Shapes s)
    (h : Legal jobs F) (e : jobs.map receipt = ls.flatMap (fun b => T.line (Table.part n b))) :
    Answer π E T d z ls jobs F := by
  match ls with
  | [] =>
    refine ⟨[],F,.done,trivial,?_,.nil,rfl,by simp [Permitted]⟩
    intro B play
    obtain rfl := List.map_eq_nil_iff.mp e
    cases play with | nil p => exact p
  | u::ls =>
    let a := jobs.take (count n u)
    let b := jobs.drop (count n u)
    have split : a ++ b = jobs := List.take_append_drop ..
    have sub := slice e
    have cost := period hn hd ok hs eq (good u List.mem_cons_self) sub.1
    have sa : Legal a F := by
      obtain ⟨B,p⟩ := h
      rw [←split] at p
      obtain ⟨C,q,_⟩ := p.cut
      exact ⟨C,q⟩
    let g := cut n a F L sa cost.1
    have sb : Legal b g.1 := by
      obtain ⟨B,p⟩ := h
      exact ⟨B,advance g.2.property.2 (split.symm ▸ p : Play (a++b) _ _)⟩
    let next := groups hn hd ok hs π E L eq ls
      (fun l hl => good l (List.mem_cons_of_mem _ hl)) b g.1 sb sub.2
    have tail := next.2.2.property
    refine ⟨⟨s,singles a,L⟩::next.1,next.2.1,.step π E g.2.val next.2.2.val,
      ⟨g.2.property.1,tail.1⟩,?_,.cons cost.2.1 tail.2.2.1,?_,?_⟩
    · intro B p
      exact tail.2.1 B (advance g.2.property.2 (split.symm ▸ p : Play (a++b) _ _))
    · change batches (singles a) :: trace next.1 = T.group u :: ls.map T.group
      exact congrArg₂ List.cons cost.2.2.1 tail.2.2.2.1
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|v
      · exact cost.2.2.2
      · exact tail.2.2.2.2 t v
termination_by ls.length

end ThinMatmul.Aspect.Splits.Mesh
