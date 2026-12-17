import PackedStart

/-!
# Size of every multi-root tensor along a chain

A convolution with exact output length has independent slices on each
of the three legs. Grouping the other two legs gives an identity matrix
inside the flattening. Applying the one-column lower bound to that
identity works in the Fourier localization, including zero divisors.
-/
namespace ThinMatmul.GroupSize
open MultiState (Shape Config schedule scheduled Split)
open MultiTensor
open PackedBranch (Shapes Plan Layout Group config)
open PackedFourier (Chain)
noncomputable section
variable {s t r n : ℕ} {F G : Shapes s}

/-- Length equation only. Positivity will follow from the suffix. -/
def Exact (p : Shape) : Prop :=
  match p.output with
  | .x => p.x + 1 = p.y + p.z
  | .y => p.y + 1 = p.z + p.x
  | .z => p.z + 1 = p.x + p.y

def Regular (F : Shapes s) : Prop := ∀ i, Exact (F i)

theorem turn (p : Shape) : Exact p.turn ↔ Exact p := by
  cases p with | mk x y z side => cases side <;> rfl

theorem reflect (p : Shape) : Exact p.reflect ↔ Exact p := by
  cases p with | mk x y z side => cases side <;> simp [Shape.reflect,Exact,Nat.add_comm]

theorem Regular.turn {D : Config s} (h : Regular D.factors) : Regular D.turn.factors :=
  fun i => (GroupSize.turn _).mpr (h i)

theorem joined (π : Split s t r) (A : Shapes t) (B : Shapes r) :
    Regular (π.join A B) ↔ Regular A ∧ Regular B := by
  unfold Regular
  rw [π.all]
  simp only [Split.join,π.at_pos,Sum.elim_inl,Sum.elim_inr]

private theorem oriented (w : PackedHistory.Batch) (sw : Bool) (F : Shapes s) :
    Regular (PackedBranch.global w sw F) ↔ Regular F := by
  unfold Regular PackedBranch.global PackedBranch.orient PackedBranch.rotate
  split <;> try split
  all_goals cases sw <;> simp [Config.turn,Config.reflect,turn,reflect]

theorem layout {j : PackedBranch.Job} (a : Layout s j) (h : Regular a.start)
    (labels : Fin j.batch.s → Fin 4) :
    Regular (a.axes (MultiState.child j.a j.b j.c labels)) := by
  rw [Layout.start,Layout.axes,oriented,joined] at h
  rw [Layout.axes,oriented,joined]
  refine ⟨fun i => ?_,h.2⟩
  by_cases hi : labels i = 3 <;>
    simp [MultiState.child,MultiState.Block.active,Interpolate.sourceLength,
      Interpolate.targetLength,Exact,hi] <;> omega

theorem Regular.plan {jobs : List PackedBranch.Job} (h : Regular F) (p : Plan s jobs F G) :
    Regular G := by
  induction p with
  | done π perm eq =>
    intro i
    obtain ⟨j,rfl⟩ := PackedBranch.onto perm i
    rw [eq] at h
    exact h j
  | @fork j _ _ a _ ih =>
    let k : PackedHistory.Rank j.batch := ⟨0,PackedHistory.bin_pos j.batch.fit⟩
    exact ih k (layout a h _)
  | sort a _ ih => exact ih (layout a h _)

theorem Regular.group {H : ℕ} {bs : List (List PackedBranch.Job)} {V : PackedBranch.Dots}
    (h : Regular F) (g : Group s H bs V F G) : Regular G := by
  induction g with
  | done => exact h
  | step p _ _ _ ih => exact ih (h.plan p)

theorem Regular.chain {ts : List PackedFourier.Ticket} (h : Regular F) (c : Chain s n ts F G) :
    Regular G := by
  induction c with
  | done => exact h
  | step π E g _ ih =>
    rw [joined] at h
    exact ih ((joined ..).mpr ⟨h.1.group g,h.2⟩)

abbrev xs (D : Config s) := schedule D.copies D.xy D.zx (Shape.x ∘ D.factors)
abbrev ys (D : Config s) := schedule D.copies D.yz D.xy (Shape.y ∘ D.factors)
abbrev zs (D : Config s) := schedule D.copies D.zx D.yz (Shape.z ∘ D.factors)

structure Positive (D : Config s) : Prop where
  copies : 0 < D.copies
  xy : 0 < D.xy
  yz : 0 < D.yz
  zx : 0 < D.zx
  live : PackedFourier.live D.factors

theorem Positive.turn {D : Config s} (h : Positive D) : Positive D.turn :=
  ⟨h.copies,h.yz,h.zx,h.xy,fun i => ⟨(h.live i).2.1,(h.live i).2.2,(h.live i).1⟩⟩

private theorem digits (p : Shape) (reg : Exact p) (pos : 0 < p.x ∧ 0 < p.y ∧ 0 < p.z)
    (x : ℕ) (hx : x < p.x) : ∃ y z, y < p.y ∧ z < p.z ∧ p.ok x y z := by
  obtain ⟨u,v,w,side⟩ := p
  cases side
  · refine ⟨min x (v-1),x-min x (v-1),?_⟩
    simp only [Shape.ok,Exact] at *
    omega
  · refine ⟨x,0,?_⟩
    simp only [Shape.ok,Exact] at *
    omega
  · refine ⟨0,x,?_⟩
    simp only [Shape.ok,Exact] at *
    omega

private theorem unique (p : Shape) {u v y z : ℕ}
    (h : p.ok u y z) (g : p.ok v y z) : u = v := by
  cases p with
  | mk a b c side => cases side <;> simp only [Shape.ok] at h g <;> omega

private theorem witness {D : Config s} (reg : Regular D.factors) (pos : Positive D)
    (x : D.X) (hx : x ∈ xs D) :
    ∃ y ∈ ys D, ∃ z ∈ zs D, ∀ v, D.good v y z ↔ v = x := by
  choose u v hu hv eq using fun k => digits (D.factors k) (reg k) (pos.live k)
    (x.2.2.2 k) (scheduled.mp hx k)
  let i : Fin D.yz := ⟨0,pos.yz⟩
  let y : D.Y := (x.1,i,x.2.1,u)
  let z : D.Z := (x.1,x.2.2.1,i,v)
  refine ⟨y,scheduled.mpr hu,z,scheduled.mpr hv,fun t => ⟨fun h => ?_,?_⟩⟩
  · exact Prod.ext h.1.1 (Prod.ext h.2.1.1 (Prod.ext h.2.1.2.symm
      (funext fun k => unique _ (h.2.2 k) (eq k))))
  · rintro rfl
    exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,eq⟩

open ScanCircuit (sumOn sumOn_cons sumOn_nil sumOn_zero)
open OuterBlocks (simultaneous)
variable {K : Type} [Lean.Grind.CommRing K] {A : Tensor K} {D : Config s}

/-- Flatten the two testing legs into a single output index. -/
private def flatten (A : Tensor K) : Tensor K where
  X := A.X
  Y := Unit
  Z := A.Y × A.Z
  xs := A.xs
  ys := [()]
  zs := PackedDigit.cross A.ys A.zs
  coeff i _ j := A.coeff i j.1 j.2

private theorem flatten_form (x : A.X → K) (y : A.Y → K) (z : A.Z → K) :
    (flatten A).form x (fun _ => 1) (fun j => y j.1 * z j.2) = A.form x y z := by
  unfold Tensor.form flatten
  simp only [sumOn_cons,sumOn_nil,Lean.Grind.Semiring.add_zero,pair_sum,
    Lean.Grind.Semiring.mul_one,Lean.Grind.Semiring.mul_assoc]

/-- Each column of this restriction tests one coordinate of the
intermediate tensor's first input. -/
private theorem columns (T : Restriction A (D.tensor K))
    (reg : Regular D.factors) (pos : Positive D) :
    Nonempty (Restriction (flatten A) (simultaneous K 1 (xs D).length 1 1)) := by
  let x := (xs D).get
  have hit (i : Fin (xs D).length) : x i ∈ xs D := List.get_mem _ _
  choose y hy z hz dual using fun i => witness reg pos (x i) (hit i)
  let f : Maps (flatten A) (simultaneous K 1 (xs D).length 1 1) :=
    { left i := T.maps.left (x i.2.1)
      right _ _ := 1
      out i a := T.maps.right (y i.2.1) a.1 * T.maps.out (z i.2.1) a.2 }
  refine ⟨f,?_⟩
  intro u _ v _ w _
  let i := u.2.1
  let j := w.2.1
  refine (flatten_form (T.maps.left (x i)) (T.maps.right (y j)) (T.maps.out (z j))).trans
    ((T.valid _ (hit i) _ (hy j) _ (hz j)).trans ?_)
  have eq : D.good (x i) (y j) (z j) ↔ u.2.1 = w.2.1 :=
    (dual j (x i)).trans ⟨fun e => Fin.ext ((MultiState.schedule_nd ..).getElem_inj.mp e),
      fun e => congrArg x e⟩
  change (if D.good (x i) (y j) (z j) then (1:K) else 0) = _
  simp only [eq,simultaneous,Tensor.prod,diag,OuterBlocks.matrix,delta,
    Subsingleton.elim u.1 v.1,Subsingleton.elim v.1 w.1,
    Subsingleton.elim u.2.2 v.2.1,Subsingleton.elim v.2.2 w.2.2,
    and_true,ite_true,Lean.Grind.Semiring.one_mul]

theorem left_le (T : Restriction A (D.tensor K)) (unit : (0:K) ≠ 1)
    (reg : Regular D.factors) (pos : Positive D) : (xs D).length ≤ A.xs.length := by
  obtain ⟨f⟩ := columns T reg pos
  have e := BudgetTransfer.left_size f unit (by decide)
  simp only [Nat.one_mul,Nat.mul_one] at e
  exact e

theorem sizes (T : Restriction A (D.tensor K)) (unit : (0:K) ≠ 1)
    (reg : Regular D.factors) (pos : Positive D) :
    (xs D).length ≤ A.xs.length ∧ (ys D).length ≤ A.ys.length ∧
      (zs D).length ≤ A.zs.length := by
  have turnT : Restriction A.cycle (D.turn.tensor K) := by
    rw [Config.tensor_turn]
    exact T.cycle
  have turnU : Restriction A.cycle.cycle (D.turn.turn.tensor K) := by
    rw [Config.tensor_turn]
    exact turnT.cycle
  exact ⟨left_le T unit reg pos,left_le turnT unit reg.turn pos.turn,
    left_le turnU unit reg.turn.turn pos.turn.turn⟩

private theorem occupied {X : Type} {l : List X} {f : X → K} (h : sumOn l f ≠ 0) :
    ∃ x ∈ l, f x ≠ 0 := by
  by_contra! empty
  exact h ((congr_sum l empty).trans (sumOn_zero l))

theorem positive_of_entry {B : Tensor K} (post : Restriction (D.tensor K) B)
    {x : B.X} {y : B.Y} {z : B.Z}
    (hx : x ∈ B.xs) (hy : y ∈ B.ys) (hz : z ∈ B.zs) (nz : B.coeff x y z ≠ 0) :
    Positive D := by
  have h := post.valid x hx y hy z hz
  rw [← h] at nz
  obtain ⟨u,hu,nz⟩ := occupied nz
  obtain ⟨v,hv,nz⟩ := occupied nz
  obtain ⟨w,hw,_⟩ := occupied nz
  exact ⟨u.1.pos,u.2.1.pos,v.2.1.pos,w.2.1.pos,
    fun i => ⟨Nat.zero_lt_of_lt (scheduled.mp hu i),
      Nat.zero_lt_of_lt (scheduled.mp hv i),Nat.zero_lt_of_lt (scheduled.mp hw i)⟩⟩

theorem positive {I x y k : ℕ} (post : Restriction (D.tensor K) (simultaneous K I x y k))
    (unit : (0:K) ≠ 1) (hi : 0 < I) (hx : 0 < x) (hy : 0 < y) (hk : 0 < k) : Positive D := by
  let i : Fin I := ⟨0,hi⟩
  let u : Fin x := ⟨0,hx⟩
  let v : Fin y := ⟨0,hy⟩
  let w : Fin k := ⟨0,hk⟩
  apply positive_of_entry post ((GroupedRect.Combine.blocks I x y).covers (i,u,v))
    ((GroupedRect.Combine.blocks I y k).covers (i,v,w))
    ((GroupedRect.Combine.blocks I x k).covers (i,u,w))
  simpa [simultaneous,Tensor.prod,diag,OuterBlocks.matrix,delta,Lean.Grind.Semiring.one_mul]
    using unit.symm

end
end ThinMatmul.GroupSize
