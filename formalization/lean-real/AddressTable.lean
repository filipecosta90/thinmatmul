import AddressScan

/-! Every scale in the simultaneous first map comes from a sparse
edge or a supplied erasure decoder. Cache membership determines the
exceptional rows even when some numerical values coincide. -/
namespace ThinMatmul.Addressed
open BoundedBank (Allowed prefix_allowed)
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

private theorem byIndex {T : Type v} (l : List T) : (List.finRange l.length).map l.get = l := by
  apply List.ext_get (by simp)
  intro i h k
  simp

def Safe.table
    (edges : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2)
    (dec : Decoders ok c) (ins : ∀ i w, A.Has (fun x => X x i w)) :
    A.Builds (2*Unpadded.cost a fs bs n c B)
      (fun D => ∀ j w i, D.Has (fun x =>
        lookup (j,w) (fun _ => 0) (Unpadded.fill a fs bs n c (X x)) i)) := by
  let L (b : Band S F) := (b.times.map (Unpadded.charge a fs n c B b)).sum
  let Y (x : U → K) (b : Band S F) (u : Nat × Fin B × List S) :=
    if u.1 ∈ b.times then outputAt a fs n c X x (b,u.1,u.2.2) u.2.1 else 0
  have one (b : Band S F) (_ : b ∈ bs) (V : Safe ok U) (av : A.Keeps V) :
      V.Builds (2*L b) (fun D => ∀ u, D.Has (fun x => Y x b u)) := by
    let Z (x : U → K) (j : Nat) (u : Fin B × List S) :=
      outputAt a fs n c X x (b,j,u.2) u.1
    have test (j : Nat) (_ : j ∈ b.times) (H : Safe ok U) (vh : V.Keeps H) :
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
  let is := List.finRange bs.length
  let readBand := bs.get
  obtain ⟨D,hd,ad,d⟩ := A.many is (fun i => L (readBand i))
    (fun x i => Y x (readBand i)) (fun i _ => one _ (List.get_mem _ _))
  have bands : is.map readBand = bs := byIndex bs
  have eqL : (is.map (fun i => L (readBand i))).sum = Unpadded.cost a fs bs n c B := by
    change _ = (bs.map L).sum
    conv => rhs; rw [← bands,List.map_map]
    rfl
  rw [eqL] at hd
  refine ⟨D,hd,ad,?_⟩
  intro j w i
  let xs := is.flatMap fun q => (readBand q).times.flatMap fun k =>
    (Cutoff.stored ((readBand q).z n) γ a.slots.entries t).map fun l => (q,k,l)
  let loc (x : U → K) (p : Fin bs.length × Nat × List S) :=
    outputAt a fs n c X x (readBand p.1,p.2)
  have fill (x : U → K) : Unpadded.fill a fs bs n c (X x) =
      xs.map (fun p => (p.2,loc x p)) := by
    unfold Unpadded.fill
    conv => lhs; rw [← bands]
    simp only [xs,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
    rfl
  simp only [fill]
  apply D.read xs Prod.snd loc
  intro u hu l
  have time : u.2.1 ∈ (readBand u.1).times := by
    obtain ⟨r,_,m⟩ := List.mem_flatMap.mp hu
    obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact hk
  have out := d u.1 (List.mem_finRange _) (u.2.1,l,u.2.2)
  simp only [Y,ite_eq_left time] at out
  exact out

end Table
end ThinMatmul.Addressed
