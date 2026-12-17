import ThinMatmul.SamplerGraph
import ThinMatmul.RecursivePacketScans
import ThinMatmul.PacketTranspose

/-!
The earlier marked-row lemma under the graph hypothesis. Both sharing directions use the
same code, chosen independently of all input arrays. The parameter a/b
is the marked fraction. Multiplying the cost by a keeps bounds integral.
-/
namespace ThinMatmul.MarkedRows
open Lean.Grind ThinMatmul.Transpose ThinMatmul.ScanCircuit ThinMatmul.ScanCost
open ThinMatmul.WeightedRows ThinMatmul.PacketRecovery

universe u
variable {I J : Type} {K : Type u} [CommRing K] [DecidableEq I] [DecidableEq J]

def Graphs := ∀ n : Nat, 0 < n → ∃ A : Fin n → List (Fin (2*n)),
  PacketPeeling.Layer A (List.finRange n) (2*n)

/-- A shared code with the computational data and numerical bounds
needed by the execution theorems. -/
structure Code (K : Type u) [CommRing K] (a b d : Nat) where
  w : Nat
  D : Nat
  E : Encoder w d D
  C : (Nat → Bool) → Decoder K w d D
  pos : 0 < w
  fit : d ≤ 8*w
  small : w ≤ d
  packet : 0 < D
  size : D*a ≤ 4609*b
  cost : E.cost ≤ 96*d
  decode : Threshold E C (cutoff (a*d) (2*b))

theorem construct (graphs : Graphs) {a b d : Nat} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 < d) : Nonempty (Code K a b d) := by
  obtain ⟨w,D,E,C,hw,hfit,hs,hp,sz,cost,hcode⟩ :=
    RecursivePacket.marked_code (K := K) graphs ha hab hd
  exact ⟨w,D,E,C,hw,hfit,hs,hp,sz,cost,hcode⟩

variable (N : Network K J I) (mark : I → Bool) {a b d B L : Nat}

/-- The two executable maps and their actual schedules, together
with the row-count bound. -/
def Shared (C : Code K a b d) (B L : Nat) : Prop :=
  (count N.outputs.entries mark a b d * 8^d ≤ N.inputs.size^d) ∧
  (allCost N mark a b C.E B * a ≤ (100*16*4609) * b * B * N.inputs.size^d * L) ∧
  (reverseAllCost N mark a b C.E B * a ≤ (401*16*4609) * b * B * N.inputs.size^d * L) ∧
  (∀ (X : Fin B → List J → K) (i : Fin B) (row : List I), row.length = d →
    cutoff (a*d) b ≤ row.countP mark →
    allBatches N mark a b C.E C.C C.pos X i row =
      sumOn (words N.inputs.entries d) (fun t => coeff (matrix N) row t * X i t)) ∧
  (∀ (Y : Fin B → List I → K) (i : Fin B) (t : List J), t ∈ words N.inputs.entries d →
    reverseAll N mark a b C.E C.C C.pos Y i t =
      sumOn (requested N.outputs.entries mark a b d) (fun row =>
        coeff (matrix N) row t * Y i row))

theorem shared (code : Code K a b d)
    (ha : 0 < a) (hb : 0 < b) (many : d ≤ B)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size*L) :
    Shared N mark code B L := by
  have fwd := shared_forward N mark a b code.E code.C _ (matrix_apply N)
    L 96 B hL base ha hb hm gap code.packet code.pos code.fit code.small many code.cost code.decode
  have rev := reverseAllCost_le N mark a b code.E L 96 B hL base ha hb hm gap
    code.packet code.pos code.fit code.small many code.cost
  refine ⟨(word_counts _ _ ha hb hm rfl gap d).1, ?_, ?_, fwd.2,
    reverseAll_correct N mark a b code.E code.C hb code.decode code.pos⟩
  · apply Nat.le_trans (Nat.mul_le_mul_right _ fwd.1)
    have := Nat.mul_le_mul_left (100*16*B*N.inputs.size^d*L) code.size
    grind
  · apply Nat.le_trans (Nat.mul_le_mul_right _ rev)
    have := Nat.mul_le_mul_left (401*16*B*N.inputs.size^d*L) code.size
    grind

theorem graphs : Graphs := fun n _ => Sampler.exists_layer n

/-- The finite version of the earlier marked-row lemma. No graph, sampler, packet or
correctness premises remain. One code works for every batch size. -/
theorem marked_rows (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size*L) :
    ∃ C : Code K a b d, ∀ B ≥ d, Shared N mark C B L := by
  obtain ⟨code⟩ := construct (K := K) graphs ha hab hd
  exact ⟨code, fun _ many => shared N mark code ha (Nat.lt_of_lt_of_le ha hab)
    many hm gap hL base⟩

end ThinMatmul.MarkedRows
