import ThinMatmul.BoundedScan
import ThinMatmul.StoppedCache
import ThinMatmul.SparsePorts

/-! Every scale in the simultaneous first map comes from a sparse
edge or a supplied erasure decoder. Cache membership determines the
exceptional rows even when some numerical values coincide. -/
namespace ThinMatmul.BoundedBank
open Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer GroupedRect
attribute [local instance] Semiring.natCast
universe w v
variable {K : Type w} [CommRing K] {ok : K → Prop}

section Table
open Bank (visitsAt outputAt outputs)
variable {U S J : Type} (A : Safe ok U)
  [DecidableEq S] [DecidableEq J] {P B t : Nat}
  {F : Type v} [Field F] [LE F] [DecidableLE F] {γ R : F}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S F)) (n : Nat)
  (c : Code K γ R t) (X : (U → K) → Fin B → List J → K)

omit [CommRing K] [DecidableEq J] in
theorem prefix_allowed (ok : K → Prop)
    (h : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (j : Nat) : Allowed ok (Unpadded.prefixNet a (fs.take j)).gates :=
  Sparse.allowed ok a.slots false _ (fun f hf => h f (List.mem_of_mem_take hf))

theorem Safe.table
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (ins : ∀ i w, A.Has (fun x => X x i w)) :
    A.Builds (2*Unpadded.cost a fs bs n c B)
      (fun D => ∀ j w i, D.Has (fun x =>
        lookup (j,w) (fun _ => 0) (Unpadded.fill a fs bs n c (X x)) i)) := by
  let L (b : Band S F) := (b.times.map (Unpadded.charge a fs n c B b)).sum
  let Y (x : U → K) (b : Band S F) (u : Nat × Fin B × List S) :=
    if u.1 ∈ b.times then outputAt a fs n c X x (b,u.1,u.2.2) u.2.1 else 0
  have one (b : Band S F) (_ : b ∈ bs) (V : Safe ok U) (av : A.Keeps V.toBank) :
      V.Builds (2*L b) (fun D => ∀ u, D.Has (fun x => Y x b u)) := by
    let Z (x : U → K) (j : Nat) (u : Fin B × List S) :=
      outputAt a fs n c X x (b,j,u.2) u.1
    have test (j : Nat) (_ : j ∈ b.times) (H : Safe ok U) (vh : V.Keeps H.toBank) :
        H.Builds (2*Unpadded.charge a fs n c B b j)
          (fun D => ∀ u, D.Has (fun x => Z x j u)) := by
      obtain ⟨D,hd,kd,out⟩ := H.cutoff_scan (Unpadded.prefixNet a (fs.take j)) (b.z n) c
        (prefix_allowed a fs ok edges j) dec X (fun i w => vh _ (av _ (ins i w)))
      exact ⟨D,hd,kd,fun u => out u.1 u.2⟩
    obtain ⟨D,hd,vd,out⟩ := V.many _ _ Z test
    refine ⟨D,hd,vd,?_⟩
    intro u
    by_cases h : u.1 ∈ b.times
    · simp only [Y,ite_eq_left h]
      exact out _ h u.2
    · simp only [Y,ite_eq_right h]
      exact D.nil
  obtain ⟨D,hd,ad,d⟩ := A.many bs L Y one
  refine ⟨D,hd,ad,?_⟩
  intro j w i
  simp only [outputs]
  apply D.read (visitsAt a bs n t γ) Prod.snd (outputAt a fs n c X)
  intro u hu l
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp h
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
  have out := d b hb (q,l,z)
  simp only [Y,ite_eq_left hq] at out
  exact out


end Table

open GroupedRect.Combine GroupedCopies IntegralList FiniteFormula
section Selected
variable {S J : Type} [DecidableEq S] [DecidableEq J]
  {P B t : Nat} {A : Type v} [Field A] [LE A] [DecidableLE A] {γ R : A}
  {d x y z r e u v : Nat}

local instance : DecidableEq (Target d x y z).X :=
  inferInstanceAs (DecidableEq (Combine.Block d x y))

variable (F : ListForm K (Target d x y z) r e)

theorem first_network (W : Nat)
    (ready : ∀ D : Safe ok (Inputs u v d x y), (∀ i, D.Has (fun X => X i)) →
      D.Builds W (fun V => ∀ (p : Grid u v) (i : Fin e), V.Has (fun X =>
        sumOn (blocks d x y).entries (fun j => F.extra i j * X (p,j))))) :
    ∃ M : Network K (Inputs u v d x y) (Rows u v d x y e),
      First F M ∧ Allowed ok M.gates ∧ M.cost ≤ u*v*(d*(x*y)) + W := by
  let s := (grid u v).pair (blocks d x y)
  have hs : s.entries.Nodup := Dense.distinct_pair _ _ grid_nd blocks_nd
  let D := Safe.start ok s hs
  obtain ⟨V,hv,dv,out⟩ := ready D (Bank.initial K s hs)
  let Y := fun (X : Inputs u v d x y → K) (p : Rows u v d x y e) =>
    sumOn (blocks d x y).entries (fun j => F.row p.2 j * X (p.1,j))
  have hit (o : Rows u v d x y e) : V.Has (fun X => Y X o) := by
    obtain ⟨p,i⟩ := o
    cases i with
    | inl i =>
      have eq : (fun X => Y X (p,Sum.inl i)) = (fun X => X (p,i)) :=
        funext (fun X => ordinary F X p i)
      rw [eq]
      exact dv _ (Bank.initial K s hs _)
    | inr i => exact out p i
  obtain ⟨M,cost,eval,safe⟩ := V.finish ((grid u v).pair (keys d x y e))
    (Dense.distinct_pair _ _ grid_nd keys_nd) Y hit
  refine ⟨M,by rw [First,eval]; intros; rfl,safe,?_⟩
  rw [cost]
  change V.N.cost ≤ s.size + W at hv
  simpa only [s,Combine.blocks,Schedule.size_pair,Schedule.size_fin,grid_size] using hv

variable (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S A))
    (n : Nat) (c : Code K γ R t)

theorem selected
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c)
    (X : (Inputs u v d x y → K) → Fin B → List J → K)
    (wired : ∀ i w, (∀ Z, X Z i w = 0) ∨ ∃ j, ∀ Z, X Z i w = Z j)
    (array : Grid u v → Fin B) (select : Fin e → Stored a bs n t γ)
    (rows : ∀ Z p i, lookup (select i).val (fun _ => 0)
      (Unpadded.fill a fs bs n c (X Z)) (array p) =
        sumOn (blocks d x y).entries (fun j => F.extra i j * Z (p,j))) :
    ∃ M : Network K (Inputs u v d x y) (Rows u v d x y e),
      First F M ∧ Allowed ok M.gates ∧ M.cost ≤ u*v*(d*(x*y)) + 2*Unpadded.cost a fs bs n c B := by
  apply BoundedBank.first_network
  intro D ins
  have data (i : Fin B) (w : List J) : D.Has (fun Z => X Z i w) := by
    rcases wired i w with h | ⟨j,h⟩
    · simp only [h]; exact D.nil
    · simp only [h]; exact ins j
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

theorem first (n : Nat) (c : Code K γ R t) (hr : 0 < R) (cap : Bounded bs n γ R)
    (last : ∀ b ∈ bs, b.hi ≤ fs.length) (hv : 0 < v)
    (ok : K → Prop)
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) :
    let F := data a fs bs ports n γ
    ∃ N : Network K (Inputs u v I x y) (Rows u v I x y F.cache.length),
      First (F.formula fs.length) N ∧ Allowed ok N.gates ∧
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
  apply BoundedBank.selected (F.formula fs.length) a fs bs n c edges dec X _ index choose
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

end Cache
end ThinMatmul.BoundedBank
