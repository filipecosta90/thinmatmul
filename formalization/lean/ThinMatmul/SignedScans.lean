import ThinMatmul.SignedPacketDecode
import ThinMatmul.MarkedRows

/-!
Each requested row in a shared scan admits a signed decoder and
a signed transpose. The sparse charges fit within the dense bounds
already used for the full packet scan and its transpose.
-/
namespace ThinMatmul.SignedPacket
open Lean.Grind ThinMatmul.PacketRecovery ThinMatmul.Transpose
open ThinMatmul.RecursivePacket ThinMatmul.PacketExpansion ThinMatmul.ScanCost
universe u
variable {I J : Type} {K : Type u} [CommRing K] {w d D a b k : Nat}

theorem signed_threshold (c : Code w) (sample : Nat → List (Fin (4*w)))
    (hs : ∀ p < d, (sample p).length = D) (hd : 0 < d) (hD : 0 < D)
    (hits : Hits sample d k) :
    ∃ C : (Nat → Bool) → Decoder K w d D, Threshold (c.sampled sample hs) C k ∧
      ∀ good, ∃ p : DecoderProgram w d D, Signed (C good) good p := by
  suffices h : ∀ good : Nat → Bool, ∃ B : Decoder K w d D,
      (k ≤ (List.range d).countP good → LeftInverse (c.sampled sample hs) B good) ∧
      ∃ p : DecoderProgram w d D, Signed B good p from
    ⟨fun good => Classical.choose (h good),fun good => (Classical.choose_spec (h good)).1,
      fun good => (Classical.choose_spec (h good)).2⟩
  intro good
  by_cases ok : k ≤ (List.range d).countP good
  · obtain ⟨p,pick,cost,proof⟩ := Code.recover_sampled.{u} sample hs c hd hD hits good ok
    refine ⟨p.coefficients pick,?_,program p pick good,?_⟩
    · intro _ x j
      rw [Plan.decode_eval,Code.sampled_eval]
      apply congrFun _ j
      apply proof
      intro i live
      simp [masked,live]
    · exact signed_of _ _ _ (Nat.le_trans (program_cost ..) (by omega)) (program_eq p pick good)
  · exact ⟨_,fun h => False.elim (ok h),_,signed_zero good⟩

/-- The per-request budgets used in allCost and reverseAllCost. -/
def Realized (c : MarkedRows.Code K a b d) : Prop :=
  ∀ good, ∃ p : DecoderProgram c.w d c.D, Signed (c.C good) good p ∧
    forwardCost p ≤ c.w * (symbols d c.D).size * 2 ∧
    backwardCost p ≤ c.w * (symbols d c.D).size * 2

theorem code (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d) :
    ∃ c : MarkedRows.Code K a b d, Realized c := by
  let D := cutoff (4608*b) a
  have h : 4608 ≤ D := by
    apply Nat.le_of_mul_le_mul_right _ ha
    exact Nat.le_trans (Nat.mul_le_mul_left 4608 hab) ((cutoff_le_iff ha).mp (Nat.le_refl _))
  obtain ⟨hk,hk',hD,sz,ample⟩ := marked_parameters ha hab hd
  obtain ⟨w,c,sample,hs,hits,hw,ratio,small⟩ := packet_data MarkedRows.graphs hk hk' ample
  obtain ⟨C,left,signed⟩ := signed_threshold (K := K) c sample hs hd hD hits
  have cost := c.sampled_cost sample hs
  refine ⟨⟨w,D,c.sampled sample hs,C,hw,ratio,small,hD,sz,by omega,left⟩,?_⟩
  intro good
  obtain ⟨p,ok⟩ := signed good
  have big : 387 ≤ (symbols d D).size := by
    rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
    exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ hd)
  have e := Nat.mul_le_mul_left w big
  rw [Nat.mul_comm w 387] at e
  have i := ok.additions
  have j := ok.reverse
  refine ⟨p,ok,?_⟩
  change forwardCost p ≤ w * (symbols d D).size * 2 ∧
    backwardCost p ≤ w * (symbols d D).size * 2
  omega

def Additive (N : Network K I J) :=
  ∀ g ∈ N.gates, match g with | .scale .. => False | _ => True

omit [CommRing K] in
theorem additive_transpose (N : Network K I J) (h : Additive N) : Additive N.transpose := by
  intro g hg
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have e := h f (List.mem_reverse.mp hf)
  cases f <;> exact e

variable [DecidableEq I] [DecidableEq J] (N : Network K I J) (mark : J → Bool) {L : Nat}

/-- Single code for all array counts, with subtraction circuits
witnessing the decoder and its transpose on every success mask. -/
theorem marked_rows (ha : 0 < a) (hab : a ≤ b) (hd : 0 < d)
    (hm : N.outputs.entries.countP (fun i => !mark i) = N.inputs.size)
    (gap : 16^b * (N.outputs.entries.countP mark)^a ≤ N.inputs.size^a)
    (hL : 0 < L) (base : N.cost ≤ N.inputs.size*L) (add : Additive N) :
    ∃ c : MarkedRows.Code K a b d, Realized c ∧ Additive N.transpose ∧
      ∀ B ≥ d, MarkedRows.Shared N mark c B L := by
  obtain ⟨c,ok⟩ := code (K := K) ha hab hd
  exact ⟨c,ok,additive_transpose N add, fun _ many =>
    MarkedRows.shared N mark c ha (Nat.lt_of_lt_of_le ha hab) many hm gap hL base⟩

end ThinMatmul.SignedPacket
