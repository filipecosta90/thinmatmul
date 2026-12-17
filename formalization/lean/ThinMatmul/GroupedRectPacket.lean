import ThinMatmul.GroupedRectScan

/-! Packet encoding and decoding. A decoder is a dense matrix
with zeros at the excluded symbols. Its input scatter and gate
costs total at most four operations per coefficient. -/
namespace ThinMatmul.GroupedRect.Bank
open Lean.Grind Std Transpose ScanCircuit WeightedScan
open PacketRecovery (Decoder Symbol symbols decode batchCost positions Position)
universe w v
variable {K : Type w} [CommRing K] {U I J : Type} {a d D : Nat} (A : Bank K U)

theorem decoder (C : Decoder K a d D) (ha : 0 < a) (good : Nat → Bool)
    (Y : (U → K) → Symbol d D → K) (ready : ∀ i, A.Has (fun x => Y x i)) :
    A.Builds (2*(a*(symbols d D).size*2))
      (fun B => ∀ j, B.Has (fun x => decode C good (Y x) j)) := by
  let L (j : Fin a) (i : Symbol d D) := if good i.1.val then C j i else 0
  have nd : (symbols d D).entries.Nodup :=
    Dense.distinct_pair _ _ (List.nodup_finRange _) (List.nodup_finRange _)
  let N := Dense.network (symbols d D) (Schedule.fin a) nd (List.nodup_finRange _) L
  obtain ⟨B,hb,ab,b⟩ := A.call N Y ready
  refine ⟨B,?_,ab,?_⟩
  · have h := Nat.le_mul_of_pos_left (symbols d D).size ha
    rw [show N.cost = _ from Dense.cost _ _ _ _ _,Schedule.size_fin] at hb
    grind
  · intro j
    have eq : (fun x => decode C good (Y x) j) = (fun x => N.eval (Y x) j) := by
      funext x
      rw [show N.eval (Y x) j = _ from Dense.correct _ _ _ _ _ _ _]
      apply MultiTensor.congr_sum
      intro i _
      cases h : good i.1.val <;> simp [L,h,Semiring.zero_mul]
    rw [eq]
    exact b j

variable [DecidableEq I] [DecidableEq J] {F : Type v} [CommRing F] [LE F] [DecidableLE F]
  {γ R : F} (N : Network K J I) (s : I → F) (c : Code K γ R d)

theorem packet (X : (U → K) → Fin c.w → List J → K)
    (ins : ∀ j w, A.Has (fun x => X x j w)) :
    let rows := requested s N.outputs.entries γ d
    let budget := batchCost c.E (positions N.inputs.entries d).size rows.length (costStart N s d)
    A.Builds (2*budget) (fun B => ∀ w ∈ rows, ∀ i,
      B.Has (fun x => oneBatch N s c (X x) w i)) := by
  let rows := requested s N.outputs.entries γ d
  let cols := positions N.inputs.entries d
  let enc (x : U → K) (j : Position N.inputs.entries d) :=
    c.E.eval (fun i => X x i j.val)
  obtain ⟨B,hb,ab,b⟩ := A.repeatCalls cols.entries c.E.cost enc
    (fun j _ V av => V.adder c.E (fun x i => X x i j.val) (fun i => av _ (ins i j.val)))
  let input (x : U → K) (p : Symbol d c.D) :=
    PacketRecovery.extend N.inputs.entries d (fun i => enc x i p)
  have data (p : Symbol d c.D) (w : List J) : B.Has (fun x => input x p w) := by
    unfold input PacketRecovery.extend
    by_cases h : w ∈ WeightedRows.words N.inputs.entries d
    · simp only [dite_eq_left h]
      exact b _ (cols.covers _) _
    · simp only [dite_eq_right h]
      exact B.nil
  let scans (x : U → K) (p : Symbol d c.D) := runStart N s d (input x p) p.1.val
  obtain ⟨H,hh,bh,h⟩ := B.repeatCalls (symbols d c.D).entries (costStart N s d) scans
    (fun p _ V bv => V.scan N s d (fun x => input x p)
      (fun w => bv _ (data p w)) p.1.val)
  let Y (x : U → K) w := decode (c.C (mask s w)) (mask s w) (fun p => scans x p w)
  obtain ⟨D,hd,hd',out⟩ := H.repeatCalls rows (c.w*(symbols d c.D).size*2) Y
    (fun w _ V hv => V.decoder (c.C _) c.pos (mask s w) (fun x p => scans x p w)
      (fun p => hv _ (h p ((symbols d c.D).covers _) w)))
  refine ⟨D,?_,thenKeep ab (thenKeep bh hd'),?_⟩
  · change D.N.cost ≤ A.N.cost + 2*(cols.entries.length*c.E.cost +
      (symbols d c.D).entries.length * costStart N s d +
      rows.length*c.w*(symbols d c.D).size*2)
    rw [Nat.mul_assoc rows.length,Nat.mul_assoc rows.length]
    omega
  · intro w hw i
    simp only [oneBatch,PacketRecovery.run_eq]
    exact out w hw i

end ThinMatmul.GroupedRect.Bank
