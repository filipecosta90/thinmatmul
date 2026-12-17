import ThinMatmul.GroupedRectRank

/-! Repeat a linear computation on independent coordinates, preserving
all register sharing within each repetition. -/
namespace ThinMatmul.GroupedRect
open Lean.Grind Transpose MultiTensor ScanCircuit
universe w
variable {K : Type w} [CommRing K] {A I O R : Type} [DecidableEq A] [DecidableEq R]

def tagged (a : A) : Gate K R → Gate K (A × R)
  | .clear i => .clear (a,i)
  | .scale c i => .scale c (a,i)
  | .add i j => .add (a,i) (a,j)
  | .sub i j => .sub (a,i) (a,j)

def slice (a : A) (x : A × R → K) := fun i => x (a,i)

theorem slice_full (a : A) (x : A × R → K) (p : List (Gate K R)) :
    slice a ((p.map (tagged a)).foldl Gate.run x) = p.foldl Gate.run (slice a x) := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext i
    cases g <;> simp [slice,tagged,Gate.run,put]

theorem slice_idle (a b : A) (ne : a ≠ b) (x : A × R → K) (p : List (Gate K R)) :
    slice a ((p.map (tagged b)).foldl Gate.run x) = slice a x := by
  induction p generalizing x with
  | nil => rfl
  | cons g p ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    funext i
    cases g <;> simp [slice,tagged,Gate.run,put,ne]

def repeatGates (l : List A) (p : List (Gate K R)) :=
  l.flatMap fun a => p.map (tagged a)

theorem slice_run (l : List A) (nd : l.Nodup) (a : A) (x : A × R → K) (p : List (Gate K R)) :
    slice a ((repeatGates l p).foldl Gate.run x) =
      if a ∈ l then p.foldl Gate.run (slice a x) else slice a x := by
  induction l generalizing x with
  | nil => simp [repeatGates]
  | cons b l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    rw [show repeatGates (b::l) p = p.map (tagged b) ++ repeatGates l p from rfl,
      List.foldl_append,ih nd]
    by_cases h : a = b
    · subst a; simp [out,slice_full]
    · simp [h,slice_idle a b h]

omit [CommRing K] [DecidableEq A] [DecidableEq R] in
theorem gate_cost (l : List A) (p : List (Gate K R)) :
    ((repeatGates l p).map Gate.cost).sum = l.length * (p.map Gate.cost).sum := by
  have same (a : A) : Gate.cost ∘ (tagged (K := K) (R := R) a) = Gate.cost := by
    funext g; cases g <;> rfl
  induction l with
  | nil => simp [repeatGates]
  | cons a l ih =>
    rw [show repeatGates (a::l) p = p.map (tagged a) ++ repeatGates l p from rfl,
        List.map_append,List.sum_append,List.map_map,same,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]

theorem scatter_at (s : Schedule R) (h : s.entries.Nodup) (f : I → R)
    (l : List I) (x : I → K) (j : R) :
    scatter f x l j = sumOn l (fun i => x i * delta j (f i)) := by
  rw [← pairing_basis s h j (scatter f x l),pairing_swap,scatter_pairing s h]
  change sumOn l (fun i => x i * basis j (f i)) = _
  simp only [basis,put,delta,eq_comm]

theorem slice_scatter (s : Schedule R) (h : s.entries.Nodup) (f : I → R)
    (l : List I) (x : A × I → K) (t : Schedule A) (nd : t.entries.Nodup) (a : A) :
    slice a (scatter (fun p : A × I => (p.1,f p.2)) x (PackedDigit.cross t.entries l)) =
      scatter f (slice a x) l := by
  funext j
  unfold slice
  rw [scatter_at (t.pair s) (Dense.distinct_pair _ _ nd h),scatter_at s h,pair_sum]
  refine Eq.trans ?_ (pick t.entries nd a (t.covers _) (fun b =>
    sumOn l (fun i => x (b,i)*delta j (f i))))
  apply congr_sum
  intro b _
  rw [mul_sum]
  apply congr_sum
  intro i _
  simp only [delta,Prod.ext_iff]
  grind

variable (t : Schedule A) (nd : t.entries.Nodup) (C : Network K I O)

def repeatNetwork : Network K (A × I) (A × O) where
  Reg := A × C.Reg
  eqReg := by letI := C.eqReg; exact inferInstance
  regs := t.pair C.regs
  distinct := Dense.distinct_pair _ _ nd C.distinct
  inputs := t.pair C.inputs
  outputs := t.pair C.outputs
  inDistinct := Dense.distinct_pair _ _ nd C.inDistinct
  outDistinct := Dense.distinct_pair _ _ nd C.outDistinct
  input p := (p.1,C.input p.2)
  output p := (p.1,C.output p.2)
  gates := repeatGates t.entries C.gates

omit [CommRing K] in
theorem repeat_cost :
    (repeatNetwork t nd C).cost = t.size * C.cost := by
  simp only [Network.cost,repeatNetwork,Schedule.size_pair,gate_cost,Nat.mul_add]
  rfl

theorem repeat_eval (x : A × I → K) (a : A) (o : O) :
    (repeatNetwork t nd C).eval x (a,o) = C.eval (slice a x) o := by
  letI := C.eqReg
  let z := scatter (fun p : A × I => (p.1,C.input p.2)) x
    (PackedDigit.cross t.entries C.inputs.entries)
  change slice a ((repeatGates t.entries C.gates).foldl Gate.run z) (C.output o) = _
  rw [slice_run _ nd,ite_eq_left (t.covers _)]
  unfold z
  rw [slice_scatter _ C.distinct _ _ _ t nd]
  rfl

end ThinMatmul.GroupedRect
