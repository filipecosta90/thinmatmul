import RawPeelSolve
import RawEncoderProgram

/-! Both repair passes and the recursive middle plan are emitted from
the same chosen graph tables as the encoder. Nothing assumes that a
packet can be fully repaired. -/
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ThinMatmul.RawPort.Repair.Peel
open PacketPeeling PacketRecovery RecursivePacket Sampler PacketExpansion
variable {I : Type} {M n b t k p d D w : ℕ}

def roundPrice (M : ℕ) :=
  scan (4*M) (lostPrice M+stride M) + runPrice M (4*M) + 1024*(M+1)
def layerPrice (M : ℕ) := 2*roundPrice M + 32

def Source.recover {G : Fin b → List (Fin n)} {lost : Fin b → Bool}
    (g : Source M G lost) (k : ℕ) (pick : Fin n → Bool)
    (q : ∀ i, Address (pick i) (lostPrice M+stride M)) :
    Address (Greedy.repair G (List.finRange b) lost k ((List.finRange n).filter pick))
      (roundPrice M) := by
  let v := marked pick q (List.finRange n)
  have h : v.raw.1.length ≤ 4*M := by
    rw [v.hit]
    exact (List.length_filter_le ..).trans (by rw [List.length_finRange];exact g.cap)
  let y := g.run k v.raw.1.length v.raw.1 h
  refine ⟨(y.raw.1,v.raw.2+y.raw.2+1024*(M+1)),?_,?_⟩
  · dsimp only;rw [y.hit,v.hit];rfl
  · exact Nat.add_le_add_right (Nat.add_le_add
      (v.fee.trans (scan_mono (by rw [List.length_finRange];exact g.cap) _))
      (y.fee.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _))) _

def make {w : ℕ} (c : Code w) (v : Encoder.Tables c) (small : w ≤ M)
    (lost : Fin (4*w) → Bool) (read : ∀ i, Address (lost i) (lostPrice M)) :
    Address (Greedy.plan c lost) (w*layerPrice M+8) := by
  match w,c with
  | _, .one => exact ⟨(.one,8),rfl,Nat.le_add_left ..⟩
  | _, @Code.join j child A B ha hb =>
    rw [Encoder.Tables] at v
    let Y : Source M B (lost ∘ last) :=
      ⟨v.2.2,by omega,by omega,by
        have e : Encoder.edges B (List.finRange (2*j)) ≤ 16*(2*(2*j)) := hb.edges
        omega,
        fun i => (read (last i)).charge (stride M)⟩
    let yy := Y.recover ((2*j+767)/768) (lost ∘ middle)
      (fun i => (read (middle i)).charge (stride M))
    have hy : yy.raw.1.1.length ≤ 4*M := by
      rw [yy.hit]
      apply Nat.le_trans (peel_size (Greedy.partial_peels _ _ _ _ _ _))
      exact (List.length_filter_le ..).trans (by rw [List.length_finRange];omega)
    let z := make child v.2.1 (by omega) (fun i => decide (i ∈ yy.raw.1.1))
      (fun i => (member i yy.raw.1.1 (by omega) hy).relax (by unfold lostPrice;omega))
    let X : Source M A (fun _ => false) :=
      ⟨v.1,by omega,by omega,by
        have e : Encoder.edges A (List.finRange j) ≤ 16*(2*j) := ha.edges
        omega,
        fun _ => ⟨(false,4),rfl,by dsimp only;have := step_size M;omega⟩⟩
    let xx := X.recover 1 (lost ∘ first)
      (fun i => (read (first i)).charge (stride M))
    refine ⟨(.join yy.raw.1.2 z.raw.1 xx.raw.1.2,
      yy.raw.2+z.raw.2+xx.raw.2+32),?_,?_⟩
    · dsimp only; rw [z.hit,yy.hit,xx.hit];rfl
    · dsimp only
      have := xx.fee
      have := yy.fee
      have := z.fee
      have h : 2*roundPrice M+32 ≤ j*layerPrice M :=
        Nat.le_mul_of_pos_left _ (Encoder.code_pos child)
      rw [Nat.mul_assoc 2 j (layerPrice M)]
      omega

end ThinMatmul.RawPort.Repair.Peel
