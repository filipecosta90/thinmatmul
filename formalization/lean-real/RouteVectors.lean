import RouteCompiled
import ChainWindows
namespace ThinMatmul.IntegralAlgebra.VectorBranch.Routed
open MultiTensor (Tensor Restriction delta)
open PackedHistory (Batch Rank Active)
open PackedRestriction (Siblings)
open PackedBranch PackedBranch.Parallel
noncomputable section
open Classical
variable {m P B l d s I Q V U W n a b c r : ℕ} {hm : 0 < m}
  {t : Batch} {j : Job} {R : Type}

variable {A D : Dots} {F G : Shapes s} {jobs : List Job} {bs : List (List Job)}
    {H : ℕ}
variable (pick : Flow.Selector (K hm))

theorem vector_group (g : Group s H bs A F G) (pos : 0 < H) (I : ℕ)
    (ok : Bounded n pick)
    (room : ∀ l ∈ bs, ∀ j ∈ l, Room n P j ∧ Oriented.FitsJob P (n^29) j) :
    Compiled P (n^29) (g.read (K hm) (Flow.reader pick) I pos) := by
  induction g with
  | done =>
    rw [Group.read]
    apply Compiled.leaf
    simp only [Routing,Restriction.pass,MultiTensor.route]
    exact ⟨Route.of_inj id (fun _ h => h) Function.injective_id,
      Route.of_inj id (fun _ h => h) Function.injective_id,
      Route.of_inj id (fun _ h => h) Function.injective_id⟩
  | step p x hp tail ih =>
    rw [Group.read]
    apply Compiled.append
    · change Compiled P (n^29) ((Flow.reader pick).block p I pos hp)
      simp only [Flow.reader]
      split
      · exact Compiled.pool p (fun j h => by
          obtain ⟨f,g⟩ := (room _ List.mem_cons_self j h).2
          exact ⟨.inl f,g⟩) I pos hp
      · rename_i f hf
        exact compiled f I (fun j h => (room _ List.mem_cons_self j h).1) (ok p pos hp f hf)
    · exact fun _ => ih (fun l h => room l (List.mem_cons_of_mem _ h))
    · exact MultiState.Config.distinct _

theorem job (hn : 0 < n) (hd : n ≤ d) {M : ℕ} (hM : 1001 ≤ M)
    (size : ClockPlan.Sized (2*2^n) j) : Room n (2^(M*d)) j := by
  have poly := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n)).le 94
  refine (Nat.mul_le_mul size.2 (Nat.mul_le_mul (Nat.mul_le_mul size.1 size.1) poly)).trans ?_
  rw [← pow_succ',← pow_add,← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := Nat.mul_le_mul_right d hM; omega)

end
end ThinMatmul.IntegralAlgebra.VectorBranch.Routed

namespace ThinMatmul.BudgetTransfer.Packed
open ChainRows IntegralAlgebra
open IntegralAlgebra.VectorBranch (depth)
open IntegralAlgebra.VectorBranch.Routed (Bounded Room)
open PackedBranch (Group Job Shapes batches)
open PackedBranch.Parallel (Flow)
open PackedFourier (loan)
open SingleRun (Three)
open SmoothOrders (Reserved lengthAt maxBits needed commonBits)
open PackedRestriction (box box_nd)
noncomputable section
variable {μ : ℕ} {plain : Bool}
variable {n d M L t m p : ℕ} {a : Three n d μ}
  {bs : List (List Job)} {U W : Shapes t}
  (b : Packed L a plain) {w : needed n a.lists → ℕ}
  (R : Reserved n (2^maxBits n) (lengthAt n a.lists) p m w)
  (small : m ≤ 2^commonBits n)
  (select : Flow.Selector (K R.1))

theorem routed_room {g : Group t (n^50) bs (loan t n) U W}
    (hM : 1001 ≤ M) (seen : Occurs g b.path.built.path) :
    ∀ l ∈ bs, ∀ j ∈ l, Room n (2^(M*d)) j ∧
      VectorBranch.Oriented.FitsJob (2^(M*d)) (n^29) j := by
  have hn := b.path.built.hn
  have hd := b.path.built.hd
  have ge := Population.mesh_size (show 257 ≤ n by omega)
  have dn : n ≤ d := (Nat.le_mul_of_pos_right _ ge.1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos _)).trans hd)
  intro l hl j hj
  exact ⟨VectorBranch.Routed.job (by omega) dn hM (b.path.sizes _ seen.mem l hl j hj).1,
    b.fits hM seen l hl j hj⟩

set_option maxRecDepth 4500 in
set_option maxHeartbeats 1600000 in
theorem routed_vectors (hM : 1001 ≤ M) (ok : Bounded n select) :
    b.Companions R small (Flow.reader select) M := by
  intro t bs U W g hl I seen _ _ pos
  have fit := b.routed_room hM seen
  have budget : 1 + VectorBranch.depth (batches bs) ≤ (stageLimit n M).steps := b.steps hM hl
  constructor
  · unfold yStages
    intro l d L J ys z u _ _ dst q
    have read := (VectorBranch.Routed.vector_group select g pos J ok fit).2.1
    exact read.stages (SingleRun.radix_size n).1 z
      (box (L 0) d) (box (L 2) d) (box_nd ..) (box_nd ..) budget dst q
  · unfold zStages
    intro l d L J ys z u _ _ dst q
    have read := (VectorBranch.Routed.vector_group select g pos J ok fit).2.2
    exact read.stages (SingleRun.radix_size n).1 z
      (box (L 1) d) (box (L 0) d) (box_nd ..) (box_nd ..) budget dst q

end
end ThinMatmul.BudgetTransfer.Packed
