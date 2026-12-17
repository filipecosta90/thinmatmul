import RawLaunch

/-! Resolve the optional input wire and every saved row by an
actual query, then carry their costs through the lookup bank. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 560000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort
open Addressed Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
universe w v
variable {K : Type w} [Lean.Grind.CommRing K] {ok : K → Prop}
  {p q M L d x y z r e u v B P t : ℕ}
  {J S : Type} [DecidableEq S] [DecidableEq J]
  {A : Type v} [Lean.Grind.Field A] [LE A] [DecidableLE A] {γ R : A}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

private abbrev initialHas {U : Type} (D : Safe ok U) (ins : ∀ i, D.Has (fun X => X i))
    (f : (U → K) → K) (a : {j : Option U // ∀ Z, f Z = (j.map Z).getD 0}) :
    D.Has (fun Z => f Z) := by
  obtain ⟨j,h⟩ := a
  cases j with
  | none => simp only [h,Option.map_none,Option.getD_none]; exact D.nil
  | some j => simp only [h,Option.map_some,Option.getD_some]; exact ins j

private def init {U : Type} [DecidableEq U] (ok : K → Prop) (s : Schedule U)
    (hs : s.entries.Nodup) (f : (U → K) → K)
    (a : {j : Option U // ∀ Z, f Z = (j.map Z).getD 0}) (g : Read a.val L) :
    Read (initialHas (Safe.start ok s hs) (Safe.initial ok s hs) f a).val (L+16) :=
  { out := (match g.out.1 with | none => Sum.inr () | some i => Sum.inl i, g.out.2+16)
    hit := by
      rw [g.hit]
      obtain ⟨j,h⟩ := a
      cases j <;> simp only [initialHas]
      · erw [mpr_val _ _ (by simp [h])];rfl
      · erw [mpr_val _ _ (by simp [h])];rfl
    fee := Nat.add_le_add_right g.fee _ }

def chooseFee (M L : ℕ) := cap (L+16+(M+L+L)) + (L+16+(M+L+L)+1)

def selected (F : ListForm K (Target d x y z) r e)
    (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, {j : Option (Inputs u v d x y) // ∀ Z, X Z i w = (j.map Z).getD 0})
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j)))
    (tab : TableSupply ok a fs bs n c edges dec B M)
    (key : ∀ i w, Read (wired i w).val L)
    (arr : ∀ j, Read (array j) L)
    (loc : ∀ i, Read (select i).val L) :
    FirstRun (Addressed.selected F a fs bs n c edges dec X wired array select rows).val
      (chooseFee M L) := by
  unfold Addressed.selected chooseFee
  apply firstNetwork
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let D := Safe.start ok s hs
  let data := fun i w => initialHas D (Safe.initial ok s hs) (fun Z => X Z i w) (wired i w)
  have run := tab D X data ((beginBank ok s hs).widen (show 1 ≤ L+16 by omega))
    (fun i w => init ok s hs _ (wired i w) (key i w))
  dsimp (config := {iota := false,proj := false}) only at run ⊢
  generalize D.table a fs bs n c X edges dec data = b at run ⊢
  obtain ⟨V,hv,dv,out⟩ := b
  dsimp only at run ⊢
  exact ⟨run.1.widen (by omega),fun j i => by
    let x := loc i
    let y := arr j
    let z := run.2 x.out.1.1 x.out.1.2 y.out.1
    refine ⟨(z.out.1,z.out.2+x.out.2+y.out.2),?_,?_⟩
    · dsimp only [z]
      erw [mpr_val _ _ (by simp only [← rows])]
      rw [(run.2 _ _ _).hit,x.hit,y.hit]
    · dsimp only
      have l := x.fee
      have m := y.fee
      have e := z.fee
      omega⟩

end ThinMatmul.RawPort
