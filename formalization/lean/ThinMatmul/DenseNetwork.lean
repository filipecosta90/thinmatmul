import ThinMatmul.ScanCircuit

/-!
A dense matrix can be used as the first map of a finite formula.
One scratch register suffices. Scatter is charged, and each coefficient
uses a copy, a scale and an addition.
-/
namespace ThinMatmul.Dense
open Lean.Grind ThinMatmul.Transpose
universe u
variable {I O : Type} {K : Type u}

theorem distinct_sum (s : Schedule I) (t : Schedule O)
    (hs : s.entries.Nodup) (ht : t.entries.Nodup) : (s.either t).entries.Nodup := by
  rw [Schedule.either, List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · simpa [List.Nodup,List.pairwise_map] using hs
  · simpa [List.Nodup,List.pairwise_map] using ht
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    simp

theorem distinct_pair (s : Schedule I) (t : Schedule O)
    (hs : s.entries.Nodup) (ht : t.entries.Nodup) : (s.pair t).entries.Nodup := by
  change (s.entries.flatMap _).Nodup
  generalize s.entries = l at *
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hs
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih hd, ?_⟩
    · simpa [List.Nodup, List.pairwise_map] using ht
    · intro a ha c hc eq
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp hc
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
      exact hn ((Prod.mk.inj eq).1.symm ▸ hj)

abbrev Reg (I O : Type) := I ⊕ O ⊕ Unit

def src (i : I) : Reg I O := .inl i
def dst (o : O) : Reg I O := .inr (.inl o)
def tmp : Reg I O := .inr (.inr ())

def one : Schedule Unit := ⟨[()], by simp⟩

def regs (s : Schedule I) (t : Schedule O) := s.either (t.either one)

variable (s : Schedule I) (t : Schedule O)
  (hs : s.entries.Nodup) (ht : t.entries.Nodup) (A : O → I → K)

theorem distinct (hs : s.entries.Nodup) (ht : t.entries.Nodup) :
    (regs s t).entries.Nodup :=
  distinct_sum _ _ hs (distinct_sum _ _ ht (by simp [one]))

def row (o : O) (l : List I) : List (Gate K (Reg I O)) :=
  l.flatMap fun i => [.clear tmp, .add tmp (src i), .scale (A o i) tmp, .add (dst o) tmp]

def program (l : List O) := l.flatMap fun o => row A o s.entries

variable [DecidableEq I] [DecidableEq O]
def network : Network K I O where
  Reg := Reg I O
  eqReg := inferInstance
  regs := regs s t
  distinct := distinct s t hs ht
  inputs := s
  outputs := t
  inDistinct := hs
  outDistinct := ht
  input := src
  output := dst
  gates := program s A t.entries

omit [DecidableEq I] [DecidableEq O] in
theorem row_cost (o : O) (l : List I) :
    ((row A o l).map Gate.cost).sum = 3*l.length := by
  induction l with
  | nil => simp [row]
  | cons i l ih =>
    unfold row at *
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.length_cons]
    simp [Gate.cost]; omega

theorem cost : (network s t hs ht A).cost = s.size + 3*s.size*t.size := by
  change s.size + ((program s A t.entries).map Gate.cost).sum = _
  have aux (l : List O) : ((program s A l).map Gate.cost).sum = 3*s.size*l.length := by
    induction l with
    | nil => simp [program]
    | cons o l ih =>
      unfold program at *
      rw [List.flatMap_cons,List.map_append,List.sum_append,ih,row_cost,List.length_cons]
      unfold Schedule.size
      grind
  rw [aux]; rfl

variable [CommRing K]
abbrev execute (v : Reg I O → K) (g : List (Gate K (Reg I O))) := g.foldl Gate.run v

theorem inputs (o : O) (l : List I) (v : Reg I O → K) (i : I) :
    execute v (row A o l) (src i) = v (src i) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    unfold row execute at *
    rw [List.flatMap_cons, List.foldl_append, ih]
    simp [Gate.run,put,src,dst,tmp]

theorem outputs (o : O) (l : List I) (v : Reg I O → K) (j : O) :
    execute v (row A o l) (dst j) = v (dst j) +
      if j = o then ScanCircuit.dot l A o (fun i => v (src i)) else 0 := by
  induction l generalizing v with
  | nil => simp [row,execute,ScanCircuit.dot] <;> grind
  | cons i l ih =>
    unfold row execute at *
    rw [List.flatMap_cons, List.foldl_append, ih]
    by_cases h : j = o <;>
      simp [Gate.run,put,src,dst,tmp,h,ScanCircuit.dot] <;> grind

theorem values (l : List O) (hl : l.Nodup) (v : Reg I O → K) (j : O) :
    execute v (program s A l) (dst j) = v (dst j) +
      if j ∈ l then ScanCircuit.dot s.entries A j (fun i => v (src i)) else 0 := by
  induction l generalizing v with
  | nil => simp [program,execute] <;> grind
  | cons o l ih =>
    obtain ⟨ho,nd⟩ := List.nodup_cons.mp hl
    unfold program execute at *
    have hx := outputs A o s.entries v j
    unfold execute at hx
    rw [List.flatMap_cons, List.foldl_append, ih nd, hx]
    by_cases h : j = o
    · subst j; simp [ho]; grind
    · have same := funext (inputs A o s.entries v)
      unfold execute at same
      rw [same]
      simp [h]; grind


include hs ht in
theorem initial (x : I → K) (r : Reg I O) :
    scatter src x s.entries r = pairing s.entries (fun i => basis r (src i)) x := by
  rw [← pairing_basis (regs s t) (distinct s t hs ht) r (scatter src x s.entries), pairing_swap, scatter_pairing _ (distinct s t hs ht), pairing_swap]

theorem correct (x : I → K) (o : O) :
    (network s t hs ht A).eval x o = ScanCircuit.dot s.entries A o x := by
  let v : Reg I O → K := scatter src x s.entries
  have left : (fun i => v (src i)) = x := by
    funext i
    unfold v
    rw [initial s t hs ht]
    have h : (fun j => basis (src i : Reg I O) (src j)) = (basis i : I → K) := by funext j; simp [basis,src,put]
    rw [h, pairing_basis _ hs]
  have right : v (dst o) = 0 := by
    unfold v
    rw [initial s t hs ht]
    have hz (l : List I) : pairing l (fun i => basis (dst o) (src i)) x = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih =>
        unfold pairing at *
        rw [List.map_cons,List.sum_cons,ih]
        simp [src,dst,basis,put]; grind
    exact hz _
  change execute v (program s A t.entries) (dst o) = _
  rw [values s A _ ht v o, left, right, ite_eq_left (t.covers o)]
  grind

end ThinMatmul.Dense
