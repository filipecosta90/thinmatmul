import StartSegment
import StartPorts

/-! Execute each root slice with its explicit layout, leaving the
remaining digits passive. A chain has the same order as its list of
slices, including the empty list. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6200
set_option cleanup.letToHave false
namespace ThinMatmul.IntegralAlgebra.Initial.Replay
open Population (ell)
open SmoothOrders (needed lengthAt Reserved reservation)
open SingleRun.Spare (reserved)
open SpareCopies Layer IntegralLayers WindowPower GradedMoments
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n d t p H P : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p m W)

open RationalStop (real)
open ChainRows (Ribbon)
variable {S T : Type} {C : ℕ} {hm : 0 < m} {s : Schedule S} {v : Schedule T}


def task (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)
    (e : Address n d (2*d) ≃ Slice n d t) : Ribbon R.1 (Place n d) (width n) :=
  enclose (frame R fit ht) (entry R fit e) (exit R fit e)
    (duplicate (idle n d t) (duplicate (suffixSize R d t) (one R t)))

theorem task_ok (hn : 513 ≤ n) (hu : d ≤ n^5) (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)
    (e : Address n d (2*d) ≃ Slice n d t) :
    Replays (task R fit ht e) (job R hn hu fit ht e) := by
  rw [task,frame_eq,entry_eq,exit_eq]
  exact (((one_ok R hn hu fit).dup _).dup _).enclose _ (frame_nd R d t) (List.nodup_finRange _) _ _

def slice (a : List (Fin (2*d))) : Ribbon R.1 (Place n d) (width n) :=
  if ok : a.Nodup ∧ a.length*(n+1) ≤ d*ell n^2 then
    task R ok.2 (RootSlices.short ok.1) (orderSlice ok.1)
  else ⟨[],[]⟩

theorem slice_ok (hn : 513 ≤ n) (hu : d ≤ n^5) (a : List (Fin (2*d))) :
    Replays (slice R a) (stage R hn hu a) := by
  unfold slice stage
  split
  · exact task_ok R hn hu _ _ _
  · exact ⟨rfl,rfl⟩

def joinTasks (xs : List (List (Fin (2*d)))) : Ribbon R.1 (Place n d) (width n) :=
  xs.foldr (fun a r => r.seq (slice R a)) (⟨[],[]⟩ : Ribbon R.1 (Place n d) (width n))

theorem join_ok (hn : 513 ≤ n) (hu : d ≤ n^5) (xs : List (List (Fin (2*d)))) :
    Replays (joinTasks R xs) (Graded.chain (xs.map (stage R hn hu))) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact (slice_ok R hn hu a).seq ih

def all (L n d : ℕ) {gs : SingleRun.Lists} {W : needed n gs → ℕ}
    (R : Reserved n H (lengthAt n gs) p m W) : Ribbon R.1 (MatrixSlot L n d) (width n) :=
  duplicate (stars L n d) (joinTasks R (pieces n d))

theorem all_ok (L : ℕ) (hn : 513 ≤ n) (hu : d ≤ n^5) :
    Replays (all L n d R) (rootCopies R L hn hu) :=
  (join_ok R hn hu _).dup _

end ThinMatmul.IntegralAlgebra.Initial.Replay
