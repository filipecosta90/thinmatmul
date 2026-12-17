import BorderRegroup
import BorderSchedule

/-! All multiplicities and states here are independent of the field.
The coarse tile size attached to each history may be any coordinatewise
lower bound on the integer return. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
noncomputable section
namespace ThinMatmul.Border
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F] {s n m : ℕ}

namespace Policy
variable (P : Policy K) (Q : Policy F)

omit [Field K] [Field F] in
theorem path_eq (h : ∀ w, P.task w = Q.task w) (s : ℕ) : P.paths s = Q.paths s := by
  induction s generalizing P Q with
  | zero => rfl
  | succ s ih =>
    have e (b : Bool) := ih (P.child b) (Q.child b) (fun w => h (b::w))
    simp only [paths,h,e]

omit [Field K] [Field F] in
theorem raw_eq (h : ∀ w, P.task w = Q.task w) (t : ∀ w, P.tree w = Q.tree w)
    (V : Box) (w : List Bool) : P.raw V w = Q.raw V w := by
  induction w generalizing P Q V with
  | nil => rfl
  | cons b w ih =>
    rw [raw,raw,ih (P.child b) (Q.child b) (fun l => h (b::l)) (fun l => t (b::l))]
    simp only [advance,h,t]

end Policy
variable {A B : Tensor K} {U V : Box}

theorem Deg.copies (A : Tensor K) (m n : ℕ) :
    Deg ((A.prod (diag K m)).prod (diag K n)) (A.prod (diag K (m*n))) :=
  (Deg.assoc ..).trans ((Deg.refl _).prod (Deg.split_count ..))

theorem stock_trim (K : Type u) [Field K] (h : n ≤ m) :
    Deg (dot K m) (dot K n) := by
  refine Deg.select id (Fin.castLE h) (Fin.castLE h) ?_
  intro i j k
  simp

theorem trim (f : Deg A B) (fit : ∀ i, U i ≤ V i) :
    Deg (space A (stocks K V)) (space B (stocks K U)) := by
  have k (i) : Deg (stocks K V i) (stocks K U i) :=
    (stock_trim K (fit i)).look i
  exact ((f.prod (k 0)).prod (k 1)).prod (k 2)

namespace Series
variable (S : Series s) (V H L : Box) (I : ℕ)

def selected (take : List Bool → Bool) := ((S.policy ℚ).paths s).filter take
def paid (w : List Bool) := (S.policy ℚ).raw V w
def deliver (w : List Bool) := returns (S.paid V w) (S.tree.count H w) L
def share (w : List Bool) := volume (S.tree.count H w) * (I / volume (order H L))

def beginning (K : Type u) [Field K] :=
  source (physical K (S.sizes 0) (S.output [])) V I

def finish (K : Type u) [Field K] (w : List Bool) :=
  source (physical K (S.sizes s) (S.output w)) (S.deliver V H L w) (S.share H L I w)

theorem stage (K : Type u) [Field K] (take : List Bool → Bool) :
    Deg (S.beginning V I K) (collect ((S.selected take).map (S.finish V H L I K))) := by
  have h := ((S.interval K V H L take).2.bundles I)
  rw [Policy.bundle,List.map_map,
    Policy.path_eq (S.policy K) (S.policy ℚ) (fun _ => rfl)] at h
  refine h.trans (Deg.mapList (S.selected take) _ _ ?_)
  intro w hw
  have len := (S.policy ℚ).lengths _ _ (List.mem_filter.mp hw).1
  dsimp only [Function.comp_def,Policy.final,finish,deliver,share,paid]
  rw [Policy.raw_eq (S.policy K) (S.policy ℚ) (fun _ => rfl) (fun _ => rfl)]
  change Deg ((source (physical K (S.sizes w.length) (S.output w)) _ _).prod _) _
  rw [len]
  exact Deg.copies .. 

theorem classes {J : Type} [DecidableEq J] (K : Type u) [Field K]
    (take : List Bool → Bool) (slots : List J) (nd : slots.Nodup) (key : List Bool → J)
    (output : J → Fin 3) (rows : J → Box)
    (eq : ∀ w ∈ S.selected take, key w ∈ slots → output (key w) = S.output w)
    (fit : ∀ w ∈ S.selected take, key w ∈ slots → ∀ i, rows (key w) i ≤ S.deliver V H L w i) :
    Deg (S.beginning V I K)
      (collect (slots.map fun j => source (physical K (S.sizes s) (output j))
        (rows j) (receive key (S.share H L I) (S.selected take) j))) := by
  refine (S.stage V H L I K take).trans (regroup key _ _ _ nd _
    (fun j => space (physical K (S.sizes s) (output j)) (stocks K (rows j))) ?_)
  intro w hw hit
  rw [eq w hw hit]
  exact (trim (Deg.refl _) (fit w hw hit)).keep _
end Series
end ThinMatmul.Border
