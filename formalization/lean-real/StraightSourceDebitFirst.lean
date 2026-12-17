import StraightSourceDebitTable

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 4500
namespace ThinMatmul.SourceDebit
open Addressed
open BoundedBank (Allowed)
open Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
attribute [local instance] Semiring.natCast
universe w v
variable {K : Type w} [CommRing K] {ok : K → Prop}

open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
section Selected
variable {S J : Type} [DecidableEq S] [DecidableEq J]
  {P B t : Nat} {A : Type v} [Field A] [LE A] [DecidableLE A] {γ R : A}
  {d x y z r e u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e)

theorem network (W : Nat)
    (build : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j)))))
    (h : ∀ D ins, ready D → ready (build D ins).dest) :
    compact (first_network F W build).val := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  exact h (Safe.start ok s hs) (Safe.initial ok s hs) (Nat.le_refl 0)

variable (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)

theorem selected_rows
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, {j : Option (Inputs u v d x y) // ∀ Z, X Z i w = (j.map Z).getD 0})
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j)))
    (small : ∀ good, compact (dec good).val) :
    compact (Addressed.selected F a fs bs n c edges dec X wired array select rows).val := by
  unfold Addressed.selected
  apply network
  intro D ins start
  extract_lets data
  have h := table D a fs bs n c X edges dec data start small
  generalize Safe.table D a fs bs n c X edges dec data = V at h ⊢
  exact h

end Selected

open StoppedList
section Cache
variable {S J : Type} {I x y k r t P : Nat}
  {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
  (ports : Ports J S K I x y k r t)

variable [DecidableEq J] [DecidableEq S] [DecidableEq (Tuple S t)] {u v : Nat}

theorem first (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (small : ∀ good, compact (dec good).val) :
    compact (Addressed.first (u:=u) a fs bs ports n c hr cap last hv ok edges dec).val := by
  unfold Addressed.first
  apply selected_rows
  exact small

end Cache
end ThinMatmul.SourceDebit
