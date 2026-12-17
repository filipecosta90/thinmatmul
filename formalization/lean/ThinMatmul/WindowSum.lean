import ThinMatmul.WindowHistory

/-!
# All branches of a reader in one application

A full validation test on an input coordinate keeps it once or
discards it. The resulting operator agrees with a sum of tensor
products, one per ranked history. No separate assumption that every
history is feasible is needed. Empty histories of support give zero.
-/
namespace ThinMatmul.ReaderPolicy.Setup
open Lean.Grind BlockVariance BlockVariance.Reader WindowShear SpareCopies
open PackedHistory Panel
universe u
variable {K : Type u} [CommRing K] {N : Nat} {l : List (Reader K N)}
    (s : Setup l) (w : History s.batches)

def canonical (w : History s.batches) := s.layout.encoded s.policy w

theorem canonical_valid (q : Word l) (h : s.Valid q w) : s.Valid (s.canonical w) w := by
  apply matches_of_branches _ _ _ _ _ _ _ h
  apply (branches_iff _ _ _ _ [] 0).mpr
  intro t f ef r read
  rw [Nat.zero_add,s.layout.iff_class]
  have visible := (branches_iff _ _ _ _ [] 0).mp (s.branches_valid q w h) t f ef r read
  rw [Nat.zero_add,s.layout.iff_class] at visible
  constructor
  · rintro ⟨a,i,k,rfl,rfl,c⟩
    rw [canonical,Layout.encoded,s.layout.encoding,decide_eq_true_eq] at c
    exact c
  · intro mem
    obtain ⟨a,i,k,rfl,rfl,_⟩ := visible.mpr mem
    refine ⟨a,i,k,rfl,rfl,?_⟩
    rw [canonical,Layout.encoded,s.layout.encoding,decide_eq_true_eq]
    exact mem

def branch : Op K (Space l) := Maps.tensor l (s.control.byRoot (s.canonical w))

theorem branch_linear : Linear (s.branch w) := by
  rw [branch,← s.control.calendar_tensor,s.control.frozen_tensor]
  exact Maps.tensor_linear _ (s.control.factors_linear _ _)

theorem on_branch (v : Vec K (Space l)) (h : s.Supports w v) :
    s.control.product s.control.calendar v = s.branch w v := by
  by_cases good : ∃ z, v z ≠ 0
  · obtain ⟨z,hz⟩ := good
    exact s.history_tensor w _ (s.canonical_valid w _ (h z hz)) v h
  · have blank : v = fun _ => 0 :=
      funext fun z => Classical.byContradiction fun nz => good ⟨z,nz⟩
    rw [blank,(s.control.product_linear _).zero,(s.branch_linear w).zero]

theorem on_sum {I : Type} (ids : List I) (hist : I → History s.batches)
    (v : I → Vec K (Space l)) (h : ∀ i ∈ ids, s.Supports (hist i) (v i)) :
    s.control.product s.control.calendar (fun z => total ids (fun i => v i z)) =
      fun z => total ids (fun i => s.branch (hist i) (v i) z) := by
  induction ids with
  | nil => exact (s.control.product_linear _).zero
  | cons i ids ih =>
    change s.control.product _ (plus (v i) (fun z => total ids (fun j => v j z))) = _
    rw [(s.control.product_linear _).add,s.on_branch _ _ (h _ List.mem_cons_self),
      ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
    rfl

def decision (z : Space l) :=
  recover s.leg s.held (s.layout.bits (coordLabels (roots l) z)) s.policy 0

def keep : Op K (Space l) := fun v z => if (s.decision z).isSome then v z else 0

def isolate : Op K (Space l) :=
  fun v z => if s.decision z = some (execute s.policy w) then v z else 0

theorem isolated (v : Vec K (Space l)) : s.Supports w (s.isolate w v) := by
  intro z ne
  unfold isolate at ne
  split at ne
  · rename_i eq
    obtain ⟨u,h,e⟩ := (recover_iff _ _ _ _ _ _).mp eq
    obtain rfl := execute_injective s.policy e
    exact h
  · contradiction

theorem partition (v : Vec K (Space l)) :
    s.keep v = fun z => total (all s.batches) (fun w => s.isolate w v z) := by
  classical
  funext z
  cases eq : s.decision z with
  | none => simp [keep,eq,isolate,total_zero]
  | some u =>
    obtain ⟨r,_,rfl⟩ := (recover_iff _ _ _ _ _ _).mp eq
    have single : ∀ w : History s.batches,
        s.isolate w v z = if r = w then v z else 0 := by
      intro w
      by_cases h : r = w
      · simp [isolate,eq,h]
      · have ne : execute s.policy r ≠ execute s.policy w :=
          fun t => h (execute_injective _ t)
        simp [isolate,eq,h,ne]
    simp only [keep,eq,Option.isSome_some,↓reduceIte,single]
    rw [total_delta _ (all_nd _),ite_eq_left (mem_all r)]

def summed : Op K (Space l) :=
  fun v z => total (all s.batches) (fun w => s.branch w (s.isolate w v) z)

theorem simultaneous (r : s.control.Cuts) :
    Stage.original r.stages ∘ s.keep = s.summed := by
  funext v
  rw [Function.comp_apply,r.correct,s.partition]
  exact s.on_sum _ id (fun w => s.isolate w v) (fun w _ => s.isolated w v)

end ThinMatmul.ReaderPolicy.Setup
