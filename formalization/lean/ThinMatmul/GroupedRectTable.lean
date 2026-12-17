import ThinMatmul.GroupedRectCutoff

/-! Compile the unpadded cache, charging each band and each time.
The schedule of keys is independent of the data. A missing key is
read as zero, without claiming that it is a stored entry. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Std Transpose ScanCircuit WeightedScan WindowPower Layer
attribute [local instance] Semiring.natCast
universe w v
variable {K : Type w} [CommRing K] {U S J T I : Type} (A : Bank K U)

theorem read {I : Type v} [DecidableEq T] (l : List I) (key : I → T) (Y : (U → K) → I → J → K)
    (ready : ∀ i ∈ l, ∀ j, A.Has (fun x => Y x i j)) (k : T) (j : J) :
    A.Has (fun x => lookup k (fun _ => 0) (l.map (fun i => (key i,Y x i))) j) := by
  induction l with
  | nil => exact A.nil
  | cons i l ih =>
    by_cases e : key i = k
    · simp only [List.map_cons,lookup,ite_eq_left e]
      exact ready i List.mem_cons_self j
    · simp only [List.map_cons,lookup,ite_eq_right e]
      exact ih (fun t ht => ready t (List.mem_cons_of_mem _ ht))

variable [DecidableEq S] [DecidableEq J] {P B t : Nat}
  {F : Type v} [Field F] [LE F] [DecidableLE F] {γ R : F}
  (a : Unpadded.Layout J S) (fs : List (Step K S P)) (bs : List (Band S F)) (n : Nat)
  (c : Code K γ R t) (X : (U → K) → Fin B → List J → K)

def visitsAt (t : Nat) (γ : F) :=
  bs.flatMap fun b => b.times.flatMap fun j =>
    (Cutoff.stored (b.z n) γ a.slots.entries t).map fun w => (b,j,w)

def outputAt (x : U → K) (u : Band S F × Nat × List S) (i : Fin B) :=
  Cutoff.evaluate (u.1.z n) γ (Unpadded.prefixNet a (fs.take u.2.1)) c (X x) i u.2.2

theorem outputs (x : U → K) :
    Unpadded.fill a fs bs n c (X x) =
      (visitsAt a bs n t γ).map (fun u => (u.2,outputAt a fs n c X x u)) := by
  simp only [Unpadded.fill,visitsAt,List.map_flatMap,List.map_map,Function.comp_def]
  rfl

theorem scheduled (x : U → K) :
    (Unpadded.fill a fs bs n c (X x)).map Prod.fst = cacheList bs a.slots t γ n := by
  simp only [Unpadded.fill,Unpadded.atTime,cacheList,Band.saved,List.map_flatMap,
    List.map_map,Function.comp_def]

theorem table (ins : ∀ i w, A.Has (fun x => X x i w)) :
    A.Builds (2*Unpadded.cost a fs bs n c B)
      (fun D => ∀ j w i, D.Has (fun x =>
        lookup (j,w) (fun _ => 0) (Unpadded.fill a fs bs n c (X x)) i)) := by
  let L (b : Band S F) := (b.times.map (Unpadded.charge a fs n c B b)).sum
  let Y (x : U → K) (b : Band S F) (u : Nat × Fin B × List S) :=
    if u.1 ∈ b.times then outputAt a fs n c X x (b,u.1,u.2.2) u.2.1 else 0
  have one (b : Band S F) (_ : b ∈ bs) (V : Bank K U) (av : A.Keeps V) :
      V.Builds (2*L b) (fun D => ∀ u, D.Has (fun x => Y x b u)) := by
    let Z (x : U → K) (j : Nat) (u : Fin B × List S) :=
      outputAt a fs n c X x (b,j,u.2) u.1
    have test (j : Nat) (_ : j ∈ b.times) (H : Bank K U) (vh : V.Keeps H) :
        H.Builds (2*Unpadded.charge a fs n c B b j)
          (fun D => ∀ u, D.Has (fun x => Z x j u)) := by
      obtain ⟨D,hd,kd,out⟩ := H.cutoff_scan (Unpadded.prefixNet a (fs.take j)) (b.z n) c
        X (fun i w => vh _ (av _ (ins i w)))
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

end ThinMatmul.GroupedRect.Bank
