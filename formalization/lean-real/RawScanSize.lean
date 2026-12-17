import RawRepair

/-! Output and intermediate tables fit even at stages j=0 or j=t-1,
including empty alphabets (where exponent zero still costs one). -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

open Sampler WeightedScan Std
universe v
variable {A : Type v} [Lean.Grind.CommRing A] [LE A] [LT A] [LawfulOrderLT A] [Std.IsLinearOrder A]
    [Lean.Grind.OrderedRing A] [DecidableLE A] {γ R : A} {d t : ℕ} {I : Type}

theorem shorter {a j : ℕ} (up : 2 ≤ M) (large : a^t ≤ M) (l : j ≤ t) :
    a^j ≤ M := by
  by_cases ha : 0 < a
  · exact (Nat.pow_le_pow_right ha l).trans large
  · have : a ≤ 1 := by omega
    exact (Nat.pow_le_pow_left this j).trans (by rw [one_pow];omega)

omit [Lean.Grind.CommRing K] [LT A] [LawfulOrderLT A] [Std.IsLinearOrder A]
  [Lean.Grind.OrderedRing A] in
theorem scan_bounds (N : Network K J I) (s : I → A) (γ : A) (up : 2 ≤ M)
    (hi : N.inputs.size^t ≤ M) (ho : N.outputs.size^t ≤ M) :
    (positions N.inputs.entries t).entries.length ≤ M ∧
      (WeightedScan.requested s N.outputs.entries γ t).length ≤ M ∧
      ∀ j < t, (WeightedScan.keys N s t j).length ≤ M*M := by
  refine ⟨?_,?_,?_⟩
  · change (positions N.inputs.entries t).size ≤ M
    rw [positions_size]; exact hi
  · unfold WeightedScan.requested
    apply List.length_filter_le .. |>.trans
    rw [ScanCircuit.words_length];exact ho
  · intro j hj
    rw [keys_length]
    apply Nat.mul_le_mul _ (shorter up hi (Nat.sub_le ..))
    unfold retained
    apply List.length_filter_le .. |>.trans
    rw [ScanCircuit.words_length]
    exact shorter up ho hj.le

theorem packet_bounds (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d)
    (_up : 2 ≤ M) (bound : 2304*d ≤ M) :
    let c := (Computed.construct ok pos hγ hd).1
    c.E.cost ≤ M ∧ (symbols d c.D).size ≤ M*M ∧ c.w ≤ M ∧ c.D ≤ M := by
  let c := (Computed.construct ok pos hγ hd).1
  have h := Greedy.count_spec pos hγ hd
  have hD : c.D ≤ M :=
    ((ScanCost.cutoff_le_iff h.1).mpr (Nat.le_mul_of_pos_right (2304*d) h.1)).trans bound
  refine ⟨c.cost.trans (by omega),?_,c.small.trans (by omega),hD⟩
  rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
  exact Nat.mul_le_mul (by omega) hD

end ThinMatmul.RawPort.Repair
