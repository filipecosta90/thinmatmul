import ThinMatmul.BoundedBank
import ThinMatmul.SparseLayerRun
import ThinMatmul.StoppedCache

/-! Compile both vector legs from sparse layers. An input goes to a single
register, and an output can be read any number of times. Transposing the
second network scatters products to any repeated destinations. -/
namespace ThinMatmul.Layer.Sparse
open Lean.Grind Transpose Dense ScanCircuit
universe u
variable {K : Type u} [CommRing K] {A S : Type} {P r : Nat}
  [DecidableEq S] (a : Schedule A) (nd : a.entries.Nodup)
  (s : Schedule S) (hs : s.entries.Nodup)
  (fs : List (Step K S P)) (srcPort : A → S) (dstPort : Fin r → S)

def vector : Network K A (Fin r) where
  Reg := Reg S S
  eqReg := inferInstance
  regs := Dense.regs s s
  distinct := Dense.distinct s s hs hs
  inputs := a
  outputs := Schedule.fin r
  inDistinct := nd
  outDistinct := List.nodup_finRange r
  input i := src (srcPort i)
  output w := bank (lastBank false fs.length) (dstPort w)
  gates := code s false fs

def vectorCost (s : Schedule S) (P len : Nat) := s.size * (3*(P+1)*len)

omit [CommRing K] in
theorem vector_cost :
    (vector a nd s hs fs srcPort dstPort).cost ≤ a.size+vectorCost s P fs.length :=
  Nat.add_le_add_left (code_cost s false fs) _

theorem vector_entry [DecidableEq A] (i : A) (w : Fin r) :
    (vector a nd s hs fs srcPort dstPort).eval (basis i) w =
      run fs (basis (srcPort i)) (dstPort w) := by
  let p : A → Reg S S := fun j => src (srcPort j)
  let v := scatter p (basis i : A → K) a.entries
  refine (congrFun (program s false fs v) (dstPort w)).trans ?_
  have eq : (fun z => v (bank false z)) = basis (srcPort i) := by
    funext z
    rw [← pairing_basis (regs s s) (distinct s s hs hs) (bank false z) v, pairing_swap]
    unfold v
    rw [scatter_pairing _ (distinct s s hs hs),pairing_basis a nd]
    simp [p,basis,put,src,bank,eq_comm]
  rw [eq]

theorem forward [DecidableEq A] (x : A → K) (w : Fin r) :
    (vector a nd s hs fs srcPort dstPort).eval x w =
      sumOn a.entries (fun i => run fs (basis (srcPort i)) (dstPort w) * x i) := by
  let C := vector a nd s hs fs srcPort dstPort
  have h := C.eval_transpose x (basis w)
  rw [pairing_swap,pairing_basis _ C.outDistinct,pairing_swap] at h
  refine h.trans ?_
  simp only [pairing,Network.transpose_entry,C,vector_entry]
  rfl

theorem reverse_leg [DecidableEq A] (x : Fin r → K) (i : A) :
    (vector a nd s hs fs srcPort dstPort).transpose.eval x i =
      sumOn (List.finRange r) (fun w => run fs (basis (srcPort i)) (dstPort w) * x w) := by
  rw [Network.transpose_apply]
  simp only [vector_entry]
  rfl

omit [CommRing K] in
theorem reverse_cost :
    (vector a nd s hs fs srcPort dstPort).transpose.cost ≤ r+vectorCost s P fs.length := by
  have h := (vector a nd s hs fs srcPort dstPort).cost_transpose
  have b := vector_cost a nd s hs fs srcPort dstPort
  change _ + a.size = _ + (Schedule.fin r).size at h
  simp only [Schedule.size,Schedule.fin,List.length_finRange] at h b ⊢
  omega

end ThinMatmul.Layer.Sparse

namespace ThinMatmul.Layer.Sparse
open Transpose BoundedBank
universe u
variable {K : Type u} {S : Type} {P : Nat}

theorem allowed (ok : K → Prop) (s : Schedule S) (b : Bool)
    (fs : List (Step K S P))
    (h : ∀ f ∈ fs, ∀ i, ∀ e ∈ (f i).main :: (f i).extra, ok e.2) :
    Allowed ok (code s b fs) := by
  induction fs generalizing b with
  | nil => intro c i m; simp [code] at m
  | cons f fs ih =>
    intro c i m
    rw [code] at m
    rcases List.mem_append.mp m with hit|rest
    · obtain ⟨j,_,w⟩ := List.mem_flatMap.mp hit
      rw [write] at w
      obtain ⟨e,he,z⟩ := List.mem_flatMap.mp ((List.mem_cons.mp w).resolve_left (by simp))
      simp only [List.mem_cons,List.not_mem_nil,or_false,Gate.scale.injEq,
        reduceCtorEq,false_or] at z
      rw [z.1]
      exact h f List.mem_cons_self j e he
    · exact ih (!b) (fun u hu => h u (List.mem_cons_of_mem _ hu)) c i rest

end ThinMatmul.Layer.Sparse
