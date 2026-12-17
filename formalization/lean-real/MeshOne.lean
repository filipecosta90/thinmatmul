import MeshInterface
import MeshGroups

/-! Executable single pass, including loan boundaries, stable placements
and concrete ranked branch leaves. The predicate `SortedFree` allows
clients to rule out all uses of the generic permutation search. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch
open MultiState (Split Shape Leg rootX)
open ClockPlan (Play)
open Scale (Loan Route)
open Scale.Loan (trace)
open SingleRun (mesh)
open Population (ell)
open PackedFourier (live)

def verified {s n d y r m t : ℕ} {z : Leg → ℝ} {T : Table s n}
    (hn : 257 ≤ n) (hd : n*Population.r n*ell n ≤ d)
    (ok : Stable z T) (hs : s ≤ 2*d) (π : Split m s t)
    (E : Shapes t) (L : Dots) (eq : L = principal n d s z)
    (jobs : List Job) (origin : Input T y r jobs) :
    Σ ts : List Loan, Σ G : Shapes s,
      {p : Route m n ts (π.join (fun _ => rootX y r) E) (π.join G E) //
        Clean p ∧ live G ∧ Aligneds T d z ts ∧ trace ts=T.lists ∧ Permitted n d ts} := by
  let F : Shapes s := fun _ => rootX y r
  have start : List.ofFn F = List.replicate s (rootX y r) := List.ofFn_const _ _
  have h : Legal jobs F := by
    obtain ⟨B,p,_⟩ := origin
    exact ⟨B,start.symm ▸ p⟩
  have e : jobs.map receipt = (mesh n).reverse.flatMap (fun b => T.line (Table.part n b)) := by
    obtain ⟨_,_,_,same⟩ := origin
    exact same.trans (full T hn).symm
  let built := groups hn hd ok hs π E L eq (mesh n).reverse
    (fun _ v => List.mem_reverse.mp v) jobs F h e
  have v := built.2.2.property
  refine ⟨built.1,built.2.1,built.2.2.val,v.1,?_,v.2.2⟩
  intro i
  obtain ⟨B,p,unit,_⟩ := origin
  have perm := v.2.1 B (start.symm ▸ p)
  obtain ⟨x,y,z⟩ := unit _ (perm.subset (List.mem_ofFn.mpr ⟨i,rfl⟩))
  simp [x,y,z]

def one_run : Pass := by
  intro s n d y r m t z T hn hd ok hs π E L eq jobs origin
  let w := verified hn hd ok hs π E L eq jobs origin
  exact ⟨w.1,w.2.1,w.2.2.val,w.2.2.property.2⟩

def SortedFree (f : Pass) :=
  ∀ {s n d y r m t : ℕ} {z : Leg → ℝ} {T : Table s n}
    (hn : 257 ≤ n) (hd : n*Population.r n*ell n ≤ d)
    (ok : Stable z T) (hs : s ≤ 2*d) (π : Split m s t)
    (E : Shapes t) (L : Dots) (eq : L = principal n d s z)
    (jobs : List Job) (origin : Input T y r jobs),
      Clean (f hn hd ok hs π E L eq jobs origin).2.2.val

theorem sorted_free : SortedFree @one_run := by
  intro s n d y r m t z T hn hd ok hs π E L eq jobs origin
  exact (verified hn hd ok hs π E L eq jobs origin).2.2.property.1

end ThinMatmul.Aspect.Splits.Mesh
