import LiveFast
import WindowRows
import LiveMaterialize

/-! Enumerate the actual dense kernels in the preorder of the selected
branch tree. This stage requires no test of integrality, boundedness or
success of the simultaneous rank restriction. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 660000
namespace ThinMatmul.IntegralAlgebra.Recover
open PackedBranch (Job Shapes Dots Plan Layout Pooled Pools returned)
open PackedBranch.Parallel (Method Flow Frame)
open PackedHistory (Rank)
open VectorBranch
open LiveCap LiveCap.Inventory
attribute [local instance high] wired
variable {m n d s u H N P B : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
    {V W : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}

structure Recipe (hm : 0 < m) where
  job : Job
  method : Method (K hm) job
  widths : Fin job.batch.s → ℕ

def Recipe.ofFrame (f : Frame (K hm) j V) : Recipe hm := ⟨j,f.method,f.widths⟩

def Recipe.Fits (s n P : ℕ) (b : Recipe hm) : Prop :=
  b.job.batch.s ≤ s ∧ ∀ i, Routed.Fits P (n^29) b.method (b.widths i)

def Recipe.build (b : Recipe hm) (h : b.Fits s n P) :=
  many b.method b.widths h.2

abbrev Entry (m : ℕ) := List (Page m × Page m)

def Recipe.emit (b : Recipe hm) : Entry m :=
  List.ofFn (fun i => tables b.method (b.widths i))

def sequences (hm : 0 < m) :
    {jobs : List Job} → {F G : Shapes s} → {q : Plan s jobs F G} → {V : Dots} →
    Flow (K hm) s W q V → List (Recipe hm)
  | _,_,_,_,_,.done _ => []
  | _,_,_,_,_,@Flow.fork _ _ _ _ j _ _ _ _ _ f g =>
    Recipe.ofFrame f :: (List.finRange j.batch.M).flatMap (fun h => sequences hm (g h))
  | _,_,_,_,_,.sort _ _ => []

theorem recipes_fit (f : Flow (K hm) s W q V) (h : Routed.Ready n f)
    (room : ∀ j ∈ jobs, Routed.Room n P j) : ∀ b ∈ sequences hm f, Recipe.Fits s n P b := by
  induction f with
  | done => simp [sequences]
  | sort => simp [sequences]
  | @fork j V l G a tail f g ih =>
    erw [Routed.Ready.eq_def] at h
    intro b hb
    rw [sequences] at hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact ⟨batch_bound a,fun i => Routed.loc (room _ List.mem_cons_self) (h.1 i)⟩
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hm
    exact ih i (h.2 i) (fun j hj => room j (List.mem_cons_of_mem _ hj)) b hi

theorem flat_size {X Y : Type} {l : List X} {f : X → List Y}
    (h : ∀ i ∈ l, (f i).length ≤ N) : (l.flatMap f).length ≤ l.length*N := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm (_*_)]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih fun j hj => h _ (List.mem_cons_of_mem _ hj))

theorem count (f : Flow (K hm) s W q V) : (sequences hm f).length ≤ calls s jobs := by
  induction f with
  | done => simp [sequences]
  | sort => simp [sequences]
  | @fork j V l G a tail f g ih =>
    have t := flat_size (l:=List.finRange j.batch.M) (f:=fun i => sequences hm (g i)) (fun i _ => ih i)
    have hj : j.batch.M ≤ 2^s := (PackedHistory.bin_le ..).trans
      (Nat.pow_le_pow_right (by decide) (batch_bound a))
    rw [List.length_finRange] at t
    rw [sequences,List.length_cons]
    apply (Nat.add_le_add_right (t.trans (Nat.mul_le_mul_right _ hj)) _).trans
    rw [calls,calls,List.length_cons,Nat.mul_succ s,pow_add,
      mul_comm (2^s),mul_assoc,Nat.succ_mul (l.length + 1)]
    exact Nat.add_le_add_left (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) _

def generate (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    Option (List (Entry m)) :=
  let r := Inventory.select hm hn z q pos ok
  let t : Option (Flow.Crop (K hm) s (target jobs H V) q V) := (target_eq jobs H V).symm ▸ r
  t.map fun c => (sequences hm c.f).map Recipe.emit

theorem generate_eq (hm : 0 < m) (hn : 513 ≤ n) (z : Adaptive)
    (q : Plan s jobs F G) {x : Pools} (pos : 0 < H) (ok : Pooled jobs H V x) :
    generate hm hn z q pos ok =
      (Inventory.select hm hn z q pos ok).map (fun c => (sequences hm c.f).map Recipe.emit) := by
  have aux (A B : Dots) (e : A = B) (r : Option (Flow.Crop (K hm) s A q V)) :
      (e ▸ r : Option (Flow.Crop (K hm) s B q V)).map (fun c => (sequences hm c.f).map Recipe.emit) =
      r.map (fun c => (sequences hm c.f).map Recipe.emit) := by cases e; rfl
  exact aux _ _ (target_eq jobs H V).symm _

end ThinMatmul.IntegralAlgebra.Recover
