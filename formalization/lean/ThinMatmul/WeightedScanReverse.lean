import ThinMatmul.WeightedScan

/-!
# Sparse reverse weighted scans

The bound W ≤ m/2 need not bound the number of output letters, since
they may have arbitrarily negative scores. The transpose therefore
scatters into registers only for those output letters whose extension
is retained. A cost is charged for each such scatter, even if several
output ports share the same register.
-/

namespace ThinMatmul.WeightedScan
open Lean.Grind Std ThinMatmul.WeightedRows
open ThinMatmul.ScanCircuit (turn turn_mem turn_undo turn_length matrix tensor lookup lookup_map
  tensor_zero tensor_congr tensor_turn sumOn)
open ThinMatmul.Transpose (Network Gate scatter put)
attribute [local instance] Semiring.natCast

universe u v
variable {I J T : Type} {A : Type v} [CommRing A] {K : Type u}
variable [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] [DecidableLE A]
variable (C : Network K J I) (rate : I → A) (d : Nat)

def allowed (p : List I) (i : I) : Bool := keep rate (p++[i])

def ports (p : List I) : List I := C.outputs.entries.filter (allowed rate p)

section Execution
variable [CommRing K]

private theorem scatter_filter [DecidableEq T] (port : I → T) (test : I → Bool)
    (x : I → K) (zero : ∀ i, ¬test i → x i = 0) (l : List I) :
    scatter port x (l.filter test) = scatter port x l := by
  let f := fun (v : T → K) (i : I) => put v (port i) (v (port i) + x i)
  suffices h : ∀ v, (l.filter test).foldl f v = l.foldl f v from h _
  induction l with
  | nil => intro; rfl
  | cons i l ih =>
    intro v
    rw [List.filter_cons, List.foldl_cons]
    split
    · rw [List.foldl_cons, ih]
    · rename_i hn
      have eq : f v i = v := by
        funext j
        simp only [f, put, zero i hn, Semiring.add_zero]
        split
        · subst j; rfl
        · rfl
      rw [eq, ih]

def sparse (p : List I) (x : I → K) : J → K :=
  letI := C.eqReg
  let init := scatter C.output x (ports C rate p)
  let v := (C.gates.reverse.map Gate.transpose).foldl Gate.run init
  fun j => v (C.input j)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem sparse_eq (p : List I) (x : I → K) (zero : ∀ i, ¬allowed rate p i → x i = 0) :
    sparse C rate p x = C.transpose.eval x := by
  letI := C.eqReg
  unfold sparse ports
  rw [scatter_filter _ _ _ zero]
  rfl

variable [DecidableEq I] [DecidableEq J]

/-- Reverse a single layer, one transposed invocation per forward key. -/
def backStep (j : Nat) (later : List I → List J → K) : List I → List J → K :=
  let entries := (keys C rate d j).map fun key =>
    (key, sparse C rate key.1 (fun i => later (key.1++[i]) key.2))
  fun p t =>
    if keep rate p then
      match t with
      | [] => 0
      | c::s => lookup (p,s) (fun _ => 0) entries c
    else 0

def backLayer (y : List I → K) : Nat → List I → List J → K
  | 0 => fun w _ => if keep rate w then y w else 0
  | n+1 => backStep C rate d (d-(n+1)) (backLayer y n)

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem backStep_eq (j : Nat) (later : List I → List J → K) {p : List I} {s : List J}
    (h : (p,s) ∈ keys C rate d j) (hp : keep rate p) (c : J) :
    backStep C rate d j later p (c::s) =
      sparse C rate p (fun i => later (p++[i]) s) c := by
  simp only [backStep, hp, ite_true]
  rw [lookup_map _ (fun key => sparse C rate key.1 (fun i => later (key.1++[i]) key.2)) _ h]

omit [LT A] [LawfulOrderLT A] [IsLinearOrder A] [OrderedRing A] in
theorem backLayer_zero (y : List I → K) (n : Nat) (p : List I) (s : List J)
    (fail : ¬keep rate p) : backLayer C rate d y n p s = 0 := by
  cases n <;> simp [backLayer, backStep, fail]

omit [CommRing K] [DecidableEq I] in
theorem keep_append (p q : List I) (h : keep rate (p++q)) : keep rate p := by
  induction q generalizing p with
  | nil => simpa using h
  | cons i q ih =>
    apply keep_prev rate p i
    apply ih
    simpa only [List.append_assoc, List.singleton_append] using h

/-- A reversed layer suffix computes a row of the transposed tensor.
    Its input is zero on words that failed any prefix test. -/
theorem backLayer_correct (y : List I → K) (n : Nat) (hn : n ≤ d)
    (p : List I) (hp : p ∈ words C.outputs.entries (d-n))
    (s : List J) (hs : s ∈ words C.inputs.entries n) :
    backLayer C rate d y n p s =
      tensor C.outputs.entries (fun j i => matrix C i j) s
        (fun q => if keep rate (p++q) then y (p++q) else 0) := by
  induction n generalizing p s with
  | zero =>
    have hnil := List.eq_nil_of_length_eq_zero ((mem_words _ _ _).mp hs).1
    subst s
    simp only [backLayer, tensor, List.append_nil]
  | succ n ih =>
    cases s with
    | nil => simp [mem_words] at hs
    | cons c s =>
      have hs' : s ∈ words C.inputs.entries n := by
        simp only [mem_words, List.length_cons, Nat.succ.injEq] at hs ⊢
        exact ⟨hs.1, fun t ht => C.inputs.covers t⟩
      by_cases hkeep : keep rate p = true
      · have hk : (p,s) ∈ keys C rate d (d-(n+1)) := by
          refine List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨hp,hkeep⟩,
            List.mem_map.mpr ⟨s, ?_, rfl⟩⟩
          rwa [show d-(d-(n+1)+1) = n by omega]
        rw [backLayer, backStep_eq _ _ _ _ _ hk hkeep,
          sparse_eq _ _ _ _ (fun i h => backLayer_zero C rate d y n _ s h),
          C.transpose_apply, tensor]
        unfold ScanCircuit.dot sumOn
        apply congrArg List.sum
        apply congrArg (List.map · C.outputs.entries)
        funext i
        apply congrArg (C.eval (ThinMatmul.Transpose.basis c) i * ·)
        have hpi : p++[i] ∈ words C.outputs.entries (d-n) := by
          have plen := ((mem_words _ _ _).mp hp).1
          rw [mem_words]
          refine ⟨by simp only [List.length_append, List.length_singleton, plen]; omega, ?_⟩
          exact fun t _ => C.outputs.covers t
        rw [ih (by omega) _ hpi _ hs']
        simp only [List.append_assoc, List.singleton_append]
      · have hnone : ∀ q, ¬keep rate (p++q) := fun q h => hkeep (keep_append _ _ _ h)
        simp only [backLayer, backStep, hkeep, Bool.false_eq_true, ite_false, hnone, tensor_zero]


/-- Evaluate the reverse scan for one starting position. Inputs y are
    indexed by the original, unrotated output words. -/
def backStart (y : List I → K) (i : Nat) : List J → K :=
  let t := backLayer C rate d (fun q => y (turn (d-i) q)) d
  fun s => t [] (turn i s)

theorem backStart_correct (y : List I → K) {i : Nat} (hi : i < d)
    (support : ∀ w : List I, w.length = d →
      ¬mask rate w i → y w = 0)
    (s : List J) (hs : s ∈ words C.inputs.entries d) :
    backStart C rate d y i s =
      tensor C.outputs.entries (fun j k => matrix C k j) s y := by
  have hlen := ((mem_words _ _ _).mp hs).1
  unfold backStart
  rw [backLayer_correct C rate d _ d (Nat.le_refl _) [] (by simp [words])
    _ (turn_mem _ i hs)]
  apply Eq.trans _ (tensor_turn C.outputs.entries (fun j k => matrix C k j) s y i)
  apply tensor_congr
  intro q hq
  rw [turn_length, hlen] at hq
  simp only [List.nil_append, hlen]
  split
  · rfl
  · rename_i hbad
    have hlen' : (turn (d-i) q).length = d := by simpa using hq
    symm
    apply support _ hlen'
    intro h
    have ht := turn_keep rate (turn (d-i) q) (i := i) (by omega)
      h
    have inv := turn_undo q (d-i)
    rw [hq, show d-(d-i)=i by omega] at inv
    rw [inv] at ht
    contradiction

end Execution

end ThinMatmul.WeightedScan
