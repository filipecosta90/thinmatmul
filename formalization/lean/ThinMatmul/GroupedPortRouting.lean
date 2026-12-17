import ThinMatmul.GroupedRectCombined

/-! Outer block ports for one vector. A port may read an input more
than once. Unassigned ports read a zero register. Transposing this
network adds all products destined for the same output coordinate. -/
namespace ThinMatmul.GroupedRect.Combine
open Lean.Grind Transpose ScanCircuit MultiTensor Dense FiniteFormula
universe w
variable {I : Type} [DecidableEq I] {d : Nat} {K : Type w} [CommRing K]

def routeNet (K : Type w) (s : Schedule I) (hs : s.entries.Nodup)
    (f : Fin d → Option I) : Network K I (Fin d) where
  Reg := Reg I (Fin d)
  eqReg := inferInstance
  regs := Dense.regs s (Schedule.fin d)
  distinct := Dense.distinct _ _ hs (List.nodup_finRange _)
  inputs := s
  outputs := Schedule.fin d
  inDistinct := hs
  outDistinct := List.nodup_finRange _
  input := src
  output j := match f j with
    | some x => src x
    | none => dst j
  gates := []

def reads (f : Fin d → Option I) (i : I) (j : Fin d) : K :=
  if f j = some i then 1 else 0

variable (s : Schedule I) (hs : s.entries.Nodup) (f : Fin d → Option I)

theorem route_eval (X : I → K) (j : Fin d) :
    (routeNet K s hs f).eval X j = sumOn s.entries (fun i => reads f i j * X i) := by
  let port : Reg I (Fin d) := match f j with
    | some x => src x
    | none => dst j
  change scatter src X s.entries port = _
  rw [initial s (Schedule.fin d) hs (List.nodup_finRange _)]
  apply congr_sum
  intro i _
  unfold port
  cases e : f j <;> simp [basis,src,dst,put,reads,e,eq_comm]

theorem route_sum (X : Fin d → K) (i : I) :
    (routeNet K s hs f).transpose.eval X i =
      sumOn (List.finRange d) (fun j => reads f i j * X j) := by
  rw [Network.transpose_apply]
  apply congr_sum
  intro j _
  rw [route_eval]
  have h := pairing_basis s hs i (fun t => (reads f t j : K))
  rw [pairing_swap] at h
  exact congrArg (· * X j) h

omit [CommRing K] in
theorem route_cost : (routeNet K s hs f).cost = s.size ∧
    (routeNet K s hs f).transpose.cost = d := by
  simp [routeNet,Network.cost,Network.transpose]

end ThinMatmul.GroupedRect.Combine
