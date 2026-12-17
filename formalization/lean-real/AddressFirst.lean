import AddressTable
namespace ThinMatmul.Addressed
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

def first_network (W : Nat)
    (ready : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j))))) :
    {M : Network K (Inputs u v d x y) (Rows u v d x y e) //
      First F M ∧ Allowed ok M.gates ∧ M.cost ≤ u*v*(d*(x*y)) + W} := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let D := Safe.start ok s hs
  obtain ⟨V,hv,dv,out⟩ := ready D (Safe.initial ok s hs)
  let Y := fun (X : Inputs u v d x y → K) (p : Rows u v d x y e) =>
    sumOn (blocks d x y).entries (fun j => F.row p.2 j * X (p.1,j))
  have hit (o : Rows u v d x y e) : V.Has (fun X => Y X o) := by
    obtain ⟨p,i⟩ := o
    cases i with
    | inl i =>
      have eq : (fun X => Y X (p,Sum.inl i)) = (fun X => X (p,i)) :=
        funext (fun X => ordinary F X p i)
      rw [eq]
      exact dv _ (Safe.initial ok s hs _)
    | inr i => exact out p i
  obtain ⟨M,cost,eval,safe⟩ := V.finish ((grid u v).pair (keys d x y e))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y hit
  refine ⟨M,by rw [First,eval]; intros; rfl,safe,?_⟩
  rw [cost]
  change V.N.cost ≤ s.size + W at hv
  simpa only [s,Combine.blocks,Schedule.size_pair,Schedule.size_fin,grid_size] using hv

variable (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)

def selected
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, {j : Option (Inputs u v d x y) // ∀ Z, X Z i w = (j.map Z).getD 0})
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j))) :
    {M : Network K (Inputs u v d x y) (Rows u v d x y e) //
      First F M ∧ Allowed ok M.gates ∧ M.cost ≤ u*v*(d*(x*y)) + 2*Unpadded.cost a fs bs n c B} := by
  apply first_network
  intro D ins
  have data (i : Fin B) (w : List J) : D.Has (fun Z => X Z i w) := by
    obtain ⟨j,h⟩ := wired i w
    cases j with
    | none => simp only [h,Option.map_none,Option.getD_none]; exact D.nil
    | some j => simp only [h,Option.map_some,Option.getD_some]; exact ins j
  obtain ⟨V,hv,dv,out⟩ := Safe.table D a fs bs n c X edges dec data
  refine ⟨V,hv,dv,?_⟩
  intro p i
  simp only [← rows]
  exact out (select i).val.1 (select i).val.2 (array p)


end Selected

open StoppedList
section Cache
variable {S J : Type} {I x y k r t P : Nat}
  {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
  [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
  (ports : Ports J S K I x y k r t)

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

def first (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) :
    let F := data a fs bs ports n γ
    {N : Network K (Inputs u v I x y) (Rows u v I x y F.cache.length) //
      First (F.formula fs.length) N ∧ Allowed ok N.gates ∧
      N.cost ≤ u*v*(I*(x*y))+2*Unpadded.cost a fs bs n c (u*v)} := by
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
  apply selected (F.formula fs.length) a fs bs n c edges dec X _ index choose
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
    exact ⟨(ports.key w).map (fun j => (pick i,j)),fun Z => by simp [X,Function.comp_def]⟩

end Cache
end ThinMatmul.Addressed
