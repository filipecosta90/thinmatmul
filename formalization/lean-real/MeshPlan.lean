import MeshMatch

/-! Every leaf is obtained by stable matching against one concrete
exchange rank, including the rank-zero reference itself. No sorted
node (which would search all functions Fin s → Fin s) is generated.
Rank decoding uses exact arithmetic, and both the input shapes and
the terminal permutation have array representations. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5200
namespace ThinMatmul.Aspect.Splits.Mesh
open PackedBranch
open PackedHistory (Rank Active Batch)
open ClockPlan
open MultiState (Split Shape child)
open LiveCap.Computed
variable {s n m t : ℕ} {j : Job} {F G : Shapes s}
  {jobs : List Job} {A B : List Shape}

def zero (b : Batch) : Rank b := ⟨0,PackedHistory.bin_pos b.fit⟩

def labels (a : Layout s j) (h : Rank j.batch) :
    {u : Fin j.batch.s → Fin 4 // u = a.active.labels h} :=
  let xs := (Unrank.decode a.active h).value
  ⟨fun i => if a.active.root i ∈ xs then 3 else 0, by
    simp only [xs,Unrank.decode_correct]; rfl⟩

def image (a : Layout s j) (h : Rank j.batch) :
    {G : Shapes s // G = a.next h} :=
  let cs := labels a h
  let g := Storage.finite (a.axes (child j.a j.b j.c cs.val))
  ⟨g.val,g.property.trans (by rw [cs.property];rfl)⟩

def base (a : Layout s j) := (image a (zero j.batch)).val

theorem base_def (a : Layout s j) : base a = a.next (zero j.batch) :=
  (image a (zero j.batch)).property

def branch (a : Layout s j) (G : Shapes s) (eq : G = base a) (h : Rank j.batch) :
    Order (image a h).val G := by
  apply rootOrder
  rw [(image a h).property,eq,base_def]
  exact (perm_next a h).trans (perm_next a _).symm

/-- The number of comparison tests made by the actual matching run,
and the decoder bit charge on the same input. -/
theorem branch_cost (a : Layout s j) (G : Shapes s) (eq : G = base a) (h : Rank j.batch) :
    (branch a G eq h).tests ≤ s*s ∧
    Unrank.tariff (Unrank.decode a.active h) ≤ (16*s+6)*(2*s+1)^2 := by
  have fit : j.batch.s ≤ s := Nat.le.intro (Storage.width a.split)
  refine ⟨(branch _ _ _ _).count,(Unrank.decode_price ..).trans ?_⟩
  gcongr

/-- Construct the branch table with a binomial count computed by exact
quotients, without a recursive Pascal expansion. -/
def gather {b : Batch} {X : Rank b → Type} (f : ∀ k, X k) :
    {g : ∀ k, X k // g = f} := by
  let r := (Unrank.rise b.s b.k).value
  have e : r = b.M := Unrank.rise_eq ..
  let u := Storage.family (fun k : Fin r => f (Fin.cast e k))
  exact ⟨fun k => cast (congrArg X (show Fin.cast e (Fin.cast e.symm k) = k from rfl))
      (u.val (Fin.cast e.symm k)), by rw [u.property];rfl⟩

def single (a : Layout s j) (G : Shapes s) (eq : G = base a) :
    {p : Plan s [j] a.start G // ClockPlan.Stable p} := by
  let leaf := fun h : Rank j.batch =>
    let σ := branch a G eq h
    let p := Storage.finite σ.index
    Plan.done (F:=a.next h) (G:=G) p.val
      (by rw [p.property];exact σ.perm)
      (by rw [p.property]; exact (image a h).property.symm.trans σ.exact)
  let table := gather (b:=j.batch) (X:=fun h => Plan s [] (a.next h) G) leaf
  exact ⟨.fork a table.val,by rw [table.property];exact fun _ => trivial⟩

def pools (a : Layout s j) : Pools :=
  let u := PackedPool.word j.p (labels a (zero j.batch)).val
  fun i => if i=j.batch.held then u else []

theorem support (a : Layout s j) (i : Fin 3) :
    PackedPool.Valid (pools a i) ∧ PackedPool.Same (events [j] i) (pools a i) ∧
    PackedPool.input (pools a i) = PackedPool.input (row j i) := by
  by_cases e : i=j.batch.held
  · simp only [pools,events,row,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Job.events,e,ite_true,(labels a (zero j.batch)).property,PackedPool.word_input]
    exact ⟨PackedPool.word_valid _ _,PackedPool.same_exchanges j.p (prototype_spec _).1
      (a.active.labels_binary _) ((prototype_spec _).2.2.1.trans (exchange_count _ _).symm),trivial⟩
  · simp only [pools,events,row,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      Job.events,e,ite_false]
    exact ⟨by simp [PackedPool.Valid],fun _ _ => rfl,trivial⟩

theorem correct (a : Layout s j) {V : Dots}
    (room : ∀ i, n^50*PackedPool.input (row j i) < V i) :
    Pooled [j] (n^50) V (pools a) :=
  ⟨fun i => (support a i).1,fun i => (support a i).2.1,
    fun i => by rw [(support a i).2.2];exact room i⟩

end ThinMatmul.Aspect.Splits.Mesh
