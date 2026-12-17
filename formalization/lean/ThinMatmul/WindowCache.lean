import ThinMatmul.SparseLayerRun
import ThinMatmul.WindowShort

/-!
# Filling the cache by weighted scans

There is one call for each band, time and sign, or one call to
the ordinary prefix network at power one. The same packet code
works for all calls. Overlapping bands and shared endpoints can
produce more than one copy of a value. They always agree.
-/
namespace ThinMatmul.WindowPower
open Lean.Grind Std Layer WeightedScan
open ScanCircuit (lookup)
attribute [local instance] Semiring.natCast
universe u v
variable {S : Type} {K : Type u} [CommRing K] {P n B t : Nat}
    {A : Type v} [Field A] [LE A] [DecidableLE A] [LT A]
    [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] {γ R : A}

def Bounded (bs : List (Band S A)) (n : Nat) (γ R : A) :=
  ∀ b ∈ bs, ∀ sign z, Cutoff.score (b.z n) γ sign z ≤ R

abbrev Table (S : Type) (K : Type u) (B : Nat) :=
  List ((Nat × List S) × (Fin B → K))

namespace Table
variable [DecidableEq S] (fs : List (Step K S P)) (bs : List (Band S A))
    (s : Schedule S) (nd : s.entries.Nodup) (n : Nat) (c : Code K γ R t)
    (X : Fin B → Tuple S t → K)

def atTime (b : Band S A) (j : Nat) : Table S K B :=
  let net := Sparse.network s nd (fs.take j)
  let y := Cutoff.evaluate (b.z n) γ net c (fun i => byWord t (X i))
  (Cutoff.stored (b.z n) γ s.entries t).map fun w => ((j,w),fun i => y i w)

def fill : Table S K B :=
  bs.flatMap fun b => b.times.flatMap (atTime fs s nd n c X b)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem keys :
    (fill fs bs s nd n c X).map Prod.fst = cacheList bs s t γ n := by
  simp only [fill,cacheList,Band.saved,atTime,List.map_flatMap,List.map_map,Function.comp_def]

theorem size :
    (fill fs bs s nd n c X).length = (cacheSlots bs s t γ n).length := by
  rw [cacheSlots_length,← keys fs bs s nd n c X,List.length_map]

theorem value (hr : 0 < R) (cap : Bounded bs n γ R)
    (j : Nat) (z : Tuple S t) (row : Fin B → K)
    (mem : ((j,entries t z),row) ∈ fill fs bs s nd n c X) (i : Fin B) :
    row i = cache fs t (X i) j z := by
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,_,hit⟩ := List.mem_flatMap.mp h
  obtain ⟨w,hw,eq⟩ := List.mem_map.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Prod.mk.inj eq).1
  have len := ((WeightedRows.mem_words _ _ _).mp
    ((Cutoff.stored_iff _ _ _ _).mp hw).1).1
  have high := ((Cutoff.stored_iff _ _ _ _).mp hw).2
  have test := Cutoff.evaluate_correct (b.z n) γ (Sparse.network s nd (fs.take a)) c
    hr (cap b hb) (fun i => byWord t (X i)) i _ len high
  have exactRow := prefix_scan s nd (fs.take a) t (X i) z
  rw [ScanCircuit.tensor_expansion,len] at exactRow
  exact (congrFun (Prod.mk.inj eq).2.symm i).trans (test.trans exactRow)

def read (data : Table S K B) (x : Tuple S t → K) (i : Fin B) (j : Nat) (z : Tuple S t) :=
  if j = 0 then x z else lookup (j,entries t z) (fun _ => 0) data i

private theorem lookup_mem {D E : Type _} [DecidableEq D] (key : D) (v : E)
    (l : List (D × E)) (m : key ∈ l.map Prod.fst) : (key,lookup key v l) ∈ l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨k,e⟩ := a
    by_cases h : key = k
    · subst k; simp [lookup]
    · have ht : key ∈ l.map Prod.fst := (List.mem_cons.mp m).resolve_left h
      simpa [lookup,h,Ne.symm h] using List.mem_cons_of_mem (k,e) (ih ht)

theorem read_eq (hr : 0 < R) (cap : Bounded bs n γ R)
    (i : Fin B) (j : Nat) (z : Tuple S t)
    (hit : j = 0 ∨ (j,z) ∈ cacheSlots bs s t γ n) :
    read (fill fs bs s nd n c X) (X i) i j z = cache fs t (X i) j z := by
  rw [read]
  split
  · rename_i eq
    subst j
    simp only [cache,List.take_zero,show run ([] : List (Step K S P)) = id from rfl,power_id]
    rfl
  · rename_i ne
    apply value fs bs s nd n c X hr cap
    apply lookup_mem
    rw [keys,← cacheSlots_exact]
    exact List.mem_map.mpr ⟨(j,z),hit.resolve_left ne,rfl⟩

end Table
end ThinMatmul.WindowPower
