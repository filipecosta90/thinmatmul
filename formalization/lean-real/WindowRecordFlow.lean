import WindowRecordDigit
import IntegerKernelExact
import WindowExport

/-! Evaluate all local pages of an actual selected flow on bounded
residues, in the order issued by the generator. The price of an entry
may vary with the recipe, active root, leg and both port numbers. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch (Job Shapes Dots Plan Pooled Pools returned)
open PackedBranch.Parallel (Flow)
open LiveCap LiveCap.Inventory
open Modular (exact_recipes)
attribute [local instance high] wired
variable {m n d s H N P : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive}

abbrev Placements (hm : 0 < m) := ∀ r : Recipe hm, Rates r
abbrev Rows (m : ℕ) := List (List (Numbers m × Numbers m))
def rowsOf (l : List (Entry m)) : Rows m := l.map (List.map rowNumbers)

def denseTrace (n N : ℕ) (p : Placements hm) (rs : List (Recipe hm))
    (h : ∀ r ∈ rs, ExactMethod r.method) : Rows m × ℕ :=
  match rs with
  | [] => ([],1)
  | r::rs =>
    let a := r.tabulate n N (h _ List.mem_cons_self) (p r)
    let b := denseTrace n N p rs (fun z hz => h z (List.mem_cons_of_mem _ hz))
    (a.1::b.1,a.2+b.2+8)

theorem denseTrace_ok (hn : 513 ≤ n) (large : n^29+1 ≤ N) (small : m ≤ N)
    (p : Placements hm) (rs : List (Recipe hm)) (h : ∀ r ∈ rs, ExactMethod r.method)
    (tiny : ∀ r ∈ rs, r.job.p+1 ≤ n^2)
    (fit : ∀ r ∈ rs, r.Fits s n P)
    (hp : ∀ r ∈ rs, ∀ a b i k, p r a b i k ≤ N) :
    (denseTrace n N p rs h).1 = rowsOf (rs.map Recipe.emit) ∧
    (denseTrace n N p rs h).2 ≤ rs.length * (pairLimit s P N + 8) + 1 ∧
    ∀ r (hr : r ∈ rs) a, legal n N r.method (h r hr) (r.widths a) := by
  induction rs with
  | nil => simp [denseTrace,rowsOf]
  | cons r rs ih =>
    have a := r.tabulated hn large small (h _ List.mem_cons_self) (tiny _ List.mem_cons_self)
      (fit _ List.mem_cons_self) (p r) (hp _ List.mem_cons_self)
    have b := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      (fun z hz => tiny z (List.mem_cons_of_mem _ hz))
      (fun z hz => fit z (List.mem_cons_of_mem _ hz)) (fun z hz => hp z (List.mem_cons_of_mem _ hz))
    refine ⟨?_,?_,?_⟩
    · rw [denseTrace]
      exact congrArg₂ List.cons a.1 b.1
    · rw [denseTrace,List.length_cons,Nat.succ_mul]
      exact (Nat.add_le_add_right (Nat.add_le_add a.2.1 b.2.1) _).trans_eq (by ac_rfl)
    · intro z hz i
      rcases List.mem_cons.mp hz with rfl|hz
      · exact a.2.2 i
      · exact b.2.2 z hz i

private def applySome {A B : Type} (x : Option A) (f : ∀ a, x = some a → B) : Option B :=
  match x with
  | none => none
  | some a => some (f a rfl)

private theorem on_some {A B : Type} (x : Option A) (f : ∀ a, x = some a → B)
    (a : A) (e : x = some a) : applySome x f = some (f a e) := by
  subst x
  rfl

def generateRecipes (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Option (List (Recipe hm)) :=
  let r := Inventory.select hm hn z q pos ok
  let t : Option (Flow.Crop (K hm) s (target jobs H V) q V) := (target_eq jobs H V).symm ▸ r
  t.map fun c => sequences hm c.f

theorem generateRecipes_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    generateRecipes hm hn z q pos ok =
      (Inventory.select hm hn z q pos ok).map (fun c => sequences hm c.f) := by
  have aux (A B : Dots) (e : A = B) (r : Option (Flow.Crop (K hm) s A q V)) :
      (e ▸ r : Option (Flow.Crop (K hm) s B q V)).map (fun c => sequences hm c.f) =
      r.map (fun c => sequences hm c.f) := by cases e; rfl
  exact aux _ _ (target_eq jobs H V).symm _

theorem generateRecipes_exact (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (rs : List (Recipe hm)) (hit : generateRecipes hm hn z q pos ok = some rs) :
    ∀ r ∈ rs, ExactMethod r.method := by
  rw [generateRecipes_eq] at hit
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact fun r hr => (exact_recipes hn z q pos ok c h r hr).1

def selectedRows (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (N : ℕ) (p : Placements hm) : Option (Rows m × ℕ) :=
  applySome (generateRecipes hm hn z q pos ok) fun rs hit =>
    denseTrace n N p rs (generateRecipes_exact hm hn z q pos ok rs hit)

theorem selectedRows_some (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x)
    (N : ℕ) (p : Placements hm) (c : Flow.Crop (K hm) s (returned jobs H V) q V)
    (hit : Inventory.select hm hn z q pos ok = some c) :
    selectedRows hm hn z q pos ok N p = some (denseTrace n N p (sequences hm c.f)
      (fun r hr => (exact_recipes hn z q pos ok c hit r hr).1)) :=
  on_some _ (fun rs h => denseTrace n N p rs (generateRecipes_exact hm hn z q pos ok rs h))
    (sequences hm c.f) (by rw [generateRecipes_eq,hit]; rfl)

end ThinMatmul.IntegralAlgebra.Recover
