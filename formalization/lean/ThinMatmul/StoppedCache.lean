import ThinMatmul.StoppedList
import ThinMatmul.PathBatch
import ThinMatmul.WindowStorageSlots

/-! The first network uses the precise row selected by each stopped
path. A padded cell at depth zero only sees the original input wiring. -/
namespace ThinMatmul.StoppedList
open Lean.Grind Std WindowPower Layer WeightedScan ScanCircuit GroupedRect
open GroupedRect.Combine FiniteFormula Transpose
attribute [local instance] Semiring.natCast
universe w h
variable {K : Type w} [CommRing K] {S J : Type} {I x y k r t P n : Nat}
  {A : Type h} [Field A] [LE A] [DecidableLE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))

def source : (t : Nat) → Tuple S t → Option (List J)
  | 0, _ => some []
  | t+1, s => (a.atSlot s.1).bind fun i => (source t s.2).map (i::·)

theorem padded_source (t : Nat) (s : Tuple S t) (X : List J → K) :
    Unpadded.padded a t X s = ((source a t s).map X).getD 0 := by
  induction t generalizing X with
  | zero => rfl
  | succ t ih =>
    rw [Unpadded.padded,Unpadded.extend,source]
    cases e : a.atSlot s.1 with
    | none => rfl
    | some i =>
      refine (ih s.2 (fun w => X (i::w))).trans ?_
      cases source a t s.2 <;> rfl

abbrev Input (I x y : Nat) := Combine.Block I x y

structure Ports (J S : Type) (K : Type w) (I x y k r t : Nat) where
  slot : Fin r → Tuple S t
  key : List J → Option (Input I x y)
  dummy : Input I x y
  right : Fin r → Input I y k → K
  output : Fin r → Input I x k → K

variable (ports : Ports J S K I x y k r t)

def data (n : Nat) (γ : A) : Data K (Tuple S t) I x y k r t P where
  plan := checked fs bs t γ n
  slot := ports.slot
  entry s := (source a t s).bind ports.key
  dummy := ports.dummy
  cache := cacheSlots bs a.slots t γ n
  covers j s hit := (cacheSlots_iff fs bs a.slots t γ n j s).mpr hit
  right := ports.right
  output := ports.output

theorem starts (n : Nat) (γ : A) (X : Input I x y → K) :
    Unpadded.padded a t (fun w => ((ports.key w).map X).getD 0) =
    (data a fs bs ports n γ).start X := by
  funext s
  rw [padded_source,Data.start]
  change _ = (((source a t s).bind ports.key).map X).getD 0
  cases source a t s <;> rfl

theorem cached (n : Nat) (γ : A) (X : Input I x y → K)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (j : Nat) (z : Tuple S t)
    (hit : (j,z) ∈ cacheSlots bs a.slots t γ n) :
    WindowPower.cache fs t ((data a fs bs ports n γ).start X) j z =
      (data a fs bs ports n γ).plan.eval ((data a fs bs ports n γ).start X) j z := by
  have live := (cacheSlots_iff fs bs a.slots t γ n j z).mp hit
  have le : j ≤ fs.length := by
    obtain ⟨b,hb,mark⟩ := List.any_eq_true.mp live
    exact Nat.le_trans (_root_.of_decide_eq_true (Bool.and_eq_true_iff.mp mark).1).2 (last b hb)
  simp only [data,checked,plan_eval _ a.slots,prefix_eq _ j le,WindowPower.cache]

private theorem lookup_hit {D E : Type _} [DecidableEq D] (key : D) (v : E)
    (l : List (D × E)) (m : key ∈ l.map Prod.fst) : (key,lookup key v l) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨k,e⟩ := a
    by_cases h : key = k
    · subst k; simp [lookup]
    · have ht : key ∈ l.map Prod.fst := (List.mem_cons.mp m).resolve_left h
      simpa [lookup,h,Ne.symm h] using List.mem_cons_of_mem (k,e) (ih ht)

variable [DecidableEq J] [DecidableEq S] [DecidableEq (Tuple S t)] {u v : Nat}

theorem first (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v) :
    let F := data a fs bs ports n γ
    ∃ N : Network K (Inputs u v I x y) (Rows u v I x y F.cache.length),
      First (F.formula fs.length) N ∧
      N.cost ≤ u*v*(I*(x*y))+2*Unpadded.cost a fs bs n c (u*v) := by
  intro F
  let pick (i : Fin (u*v)) : Grid u v := (Copies.major hv i,Copies.minor hv i)
  let index (p : Grid u v) := Copies.combine p.1 p.2
  let X (Z : Inputs u v I x y → K) (i : Fin (u*v)) (w : List J) :=
    ((ports.key w).map (fun j => Z (pick i,j))).getD 0
  let choose (i : Fin F.cache.length) : Stored a bs n t γ :=
    let e := F.cache.get i
    ⟨(e.1,entries t e.2), by
      rw [← cacheSlots_exact]
      exact List.mem_map.mpr ⟨e,List.get_mem _ _,rfl⟩⟩
  apply selected (F.formula fs.length) a fs bs n c X _ index choose
  · intro Z p i
    let e := F.cache.get i
    let Y (j : Fin (u*v)) := Unpadded.padded a t (X Z j)
    have eq : Y (index p) = F.start (fun j => Z (p,j)) := by
      unfold Y X pick index
      rw [Copies.major_combine,Copies.minor_combine]
      exact starts a fs bs ports n γ _
    have hint : (e.1,entries t e.2) ∈ cacheList bs a.slots t γ n := (choose i).property
    rw [← Table.keys fs bs a.slots a.distinct n c Y] at hint
    have atRow := Table.value fs bs a.slots a.distinct n c Y hr cap e.1 e.2 _
      (lookup_hit (e.1,entries t e.2) (fun _ => 0) _ hint) (index p)
    rw [eq] at atRow
    rw [Unpadded.same_table _ _ _ _ _ _ hr cap]
    refine atRow.trans ((cached a fs bs ports n γ _ last e.1 e.2 (List.get_mem F.cache i)).trans ?_)
    exact (F.linear (fun j => Z (p,j)) e.1 e.2).symm
  · intro i w
    unfold X
    cases ports.key w with
    | none => exact .inl fun _ => rfl
    | some j => exact .inr ⟨(pick i,j),fun _ => rfl⟩

end ThinMatmul.StoppedList
