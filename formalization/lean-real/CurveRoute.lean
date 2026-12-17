import CurveRoom
import ThinMatmul.PackedFourierTarget

/-! Extract the contiguous groups of one run as a physical route. Each
job is its own pooled block, so digits can return before the next job. -/
set_option autoImplicit false
namespace ThinMatmul.Aspect.Splits
open PackedBranch (Job Shapes Group Dots batches returned)
open PackedFourier (live)
open SingleRun (mesh)
open MultiState (Shape Split rootX Leg)
open ClockPlan (Play)
open Scale (Loan Route)
open Scale.Loan (trace)
noncomputable section
variable {s n d y r m t : ℕ} {jobs : List Job} {A B : List Shape}
  {z : Leg → ℝ} {w : Choice} {T : Table s n} {V : Dots}

theorem cut (h : Play jobs A B) (F : Shapes s) (p : (List.ofFn F).Perm A)
    (fit : Ready n jobs V) :
    ∃ G : Shapes s, (List.ofFn G).Perm B ∧
      Nonempty (Group s (n^50) (singles jobs) V F G) := by
  induction jobs generalizing F A V with
  | nil =>
    cases h with
    | nil e => exact ⟨F,p.trans e,⟨.done⟩⟩
  | cons j l ih =>
    obtain ⟨C,H₁,H₂⟩ := Play.cut (u:=[j]) (v:=l) h
    obtain ⟨G,q,⟨plan⟩⟩ := H₁.plan F p
    obtain ⟨J,v,⟨tail⟩⟩ := ih H₂ G q fit.2
    let pool := fun i => row j i
    have ok : PackedBranch.Pooled [j] (n^50) V pool :=
      ⟨fun i => (PackedBranch.events_spec [j] i).1,fun _ _ _ => rfl,fit.1⟩
    exact ⟨J,v,⟨.step plan pool ok tail⟩⟩

def Aligned (T : Table s n) (d : ℕ) (z : Leg → ℝ) (bands : List ℕ) (t : Loan) :=
  bands ∈ mesh n ∧ ∃ jobs : List Job, jobs.map receipt = T.line (Table.part n bands) ∧
    Ready n jobs (principal n d s z) ∧
    t = ⟨s,singles jobs,principal n d s z⟩

def Aligneds (T : Table s n) (d : ℕ) (z : Leg → ℝ) (ts : List Loan) :=
  List.Forall₂ (Aligned T d z) (mesh n).reverse ts

def Permitted (n d : ℕ) (ts : List Loan) :=
  ∀ t ∈ ts, ∀ l ∈ t.blocks, ∀ j ∈ l, sane n (2*d) j

theorem Permitted.append {ts us : List Loan} (a : Permitted n d ts) (b : Permitted n d us) :
    Permitted n d (ts++us) := by
  intro t h
  exact (List.mem_append.mp h).elim (a t) (b t)

structure Stable (z : Leg → ℝ) (T : Table s n) : Prop where
  law : Gains.Law axes z
  balanced : Balanced z T.choose (pairs n)
  floor : ∀ i, 1/(18*√(n:ℝ)) ≤ rate z i

theorem groups (hn : 257 ≤ n) (hd : n*Population.r n*Population.ell n ≤ d)
    (ok : Stable z T) (hs : s ≤ 2*d) (π : Split m s t) (E : Shapes t)
    (ls : List (List ℕ)) (good : ∀ l ∈ ls, l ∈ mesh n)
    (h : Play jobs A B) (e : jobs.map receipt = ls.flatMap (fun b => T.line (Table.part n b)))
    (F : Shapes s) (p : (List.ofFn F).Perm A) :
    ∃ (ts : List Loan) (G : Shapes s), (List.ofFn G).Perm B ∧
      List.Forall₂ (Aligned T d z) ls ts ∧ trace ts = ls.map T.group ∧
      Permitted n d ts ∧ Nonempty (Route m n ts (π.join F E) (π.join G E)) := by
  induction ls generalizing jobs A F with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp e
    cases h with
    | nil q => exact ⟨[],F,p.trans q,.nil,rfl,by simp [Permitted],⟨.done⟩⟩
  | cons l ls ih =>
    rw [List.flatMap_cons] at e
    obtain ⟨u,v,rfl,eu,ev⟩ := List.map_eq_append_iff.mp e
    obtain ⟨C,h₁,h₂⟩ := h.cut
    have hb := good l List.mem_cons_self
    obtain ⟨a,b,g⟩ := interval hn hb
    have cap := bounds eu (fun q m => by
      rw [←g]; exact List.mem_append_left _ (List.mem_append_right _ m))
    have fit : Ready n u (principal n d s z) := by
      apply ready hn cap
      intro i
      rw [line_eq T eu,principal]
      apply Nat.pow_le_pow_right (by decide)
      simpa only [idx_axis] using reserve ok.law hn hd ok.balanced (axis i) (ok.floor _) hb
    obtain ⟨G,r,⟨g⟩⟩ := cut h₁ F p fit
    obtain ⟨H,J,perm,same,tr,st,⟨tail⟩⟩ :=
      ih (fun b hb => good b (List.mem_cons_of_mem _ hb)) h₂ ev G r
    refine ⟨⟨s,singles u,principal n d s z⟩::H,J,perm,
      .cons ⟨hb,u,eu,fit,rfl⟩ same,?_,?_,⟨.step π E g tail⟩⟩
    · change batches (singles u) :: trace H = T.group l :: _
      rw [single_eq,line_eq T eu,tr]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · intro block hblock j hj
        obtain ⟨j',hj',rfl⟩ := List.mem_map.mp hblock
        obtain rfl := List.mem_singleton.mp hj
        exact ⟨(cap _ hj').1,(cap _ hj').2.trans hs⟩
      · exact st t ht

theorem full (T : Table s n) (hn : 257 ≤ n) :
    (mesh n).reverse.flatMap (fun b => T.line (Table.part n b)) = script T.choose s (pairs n) := by
  rw [← T.script_eq (u:=[]) (v:=pairs n) rfl,Table.line,← table_flat hn]
  simp only [List.reverse_flatMap,List.flatMap_assoc,Table.line,Function.comp_def]

def FromRoot (T : Table s n) (y r : ℕ) :=
  ∃ jobs B, Play jobs (List.replicate s (rootX y r)) B ∧
    (∀ b ∈ B, b.x = 1 ∧ b.y = 1 ∧ b.z = 1) ∧ jobs.map receipt = script T.choose s (pairs n)

theorem initial (w : Choice) (n : ℕ) :
    ∃ y r, y+r+1 ≤ 2^(n+1) ∧ ∀ s, FromRoot (⟨w⟩ : Table s n) y r := by
  obtain ⟨x,y,r,h,play⟩ := run w (x:=0) (y:=0) (z:=0) (Dyadic.path (Dyadic.level n) n) rfl
  refine ⟨y,r,by rw [pow_succ']; omega,fun s => ?_⟩
  obtain ⟨jobs,p,eq⟩ := play s
  refine ⟨jobs,_,p,?_,eq⟩
  intro b hb
  simp [ClockPlan.roots,ClockPlan.copies] at hb
  rcases hb with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide

theorem one_run (hn : 257 ≤ n) (hd : n*Population.r n*Population.ell n ≤ d)
    (ok : Stable z T) (hs : s ≤ 2*d) (π : Split m s t) (E : Shapes t)
    (origin : FromRoot T y r) :
    ∃ (ts : List Loan) (G : Shapes s), live G ∧ Aligneds T d z ts ∧
      trace ts = T.lists ∧ Permitted n d ts ∧
      Nonempty (Route m n ts (π.join (fun _ => rootX y r) E) (π.join G E)) := by
  obtain ⟨jobs,B,p,unit,e⟩ := origin
  rw [← full T hn] at e
  obtain ⟨ts,G,perm,same,tr,c⟩ := groups hn hd ok hs π E (mesh n).reverse
    (fun _ h => List.mem_reverse.mp h) p e (fun _ => rootX y r) (by rw [List.ofFn_const])
  refine ⟨ts,G,?_,same,tr,c⟩
  intro i
  obtain ⟨x,y,z⟩ := unit _ (perm.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simp [x,y,z]

end
end ThinMatmul.Aspect.Splits
