import RawRepairRun

/-! Walk all nested repair schedules, copying the repaired Y outputs into
the inner stage and retaining old X inputs for the last stage. Prefix
tags, index shifts and tests are charged even if the selector chooses
a branch whose graft produced no new gate. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

def span {w : ℕ} (p : Plan w) := p.cost+4*w
theorem positive {w : ℕ} (p : Plan w) : 0 < w := by
  induction p with
  | one => decide
  | join => omega

def plans {n t w : ℕ} (A : Bank K U) (p : Plan w) (X : (U → K) → Fin (4*w) → K)
    (hx : ∀ i, Has A (fun x => X x i)) (v : RawCode A.N t)
    (xi : ∀ i, Address (hx i).val n) (size : w ≤ M) (room : n+stride M*span p ≤ H) :
    let f := Computed.plan A p X hx
    Ready f (spent t H (span p)) (stride M*span p) ×
      (∀ i, Address (f.out i).val (n+stride M*span p)) := by
  match w,p with
  | _, .one =>
    rw [Computed.plan]
    refine ⟨⟨v.widen (Nat.le_add_right ..),(same A).relax (Nat.zero_le _)⟩,
      fun _ => ((xi 0).charge (stride M)).relax ?_⟩
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by decide)) _
  | _, .join py inner px =>
    rw [Computed.plan]
    have L : 1+work py+span inner+work px ≤ span (.join py inner px) := by
      have := positive inner
      unfold span
      rw [Plan.cost]
      omega
    have h := Nat.mul_le_mul_left (stride M) L
    rw [Nat.mul_add _ _ (work px),Nat.mul_add _ _ (span inner),Nat.mul_add _ 1 (work py),
      Nat.mul_one] at h
    let y := fun x => PacketPeeling.run (X x ∘ last) py (X x ∘ middle)
    let b := Computed.run A py (fun x => X x ∘ middle) (fun x => X x ∘ last)
      (fun i => hx _) (fun i => hx _)
    let bys := repairs (H:=H) (M:=M) A py (fun x => X x ∘ middle) (fun x => X x ∘ last)
      (fun i => hx _) (fun i => hx _) v (fun i => (xi (middle i)).charge (stride M))
      (fun i => (xi (last i)).charge (stride M)) (by omega) (by omega)
    let e := Computed.plan b.after inner y b.out
    let bes := plans b.after inner y b.out bys.1.code bys.2 (by omega) (by omega)
    let prev := together bys.1.saved bes.1.saved
    let fin := repairs (H:=H) (M:=M) e.after px (fun x => X x ∘ first)
      (fun x => inner.eval (y x)) (fun i => e.old _ (b.old _ (hx (first i)))) e.out
      bes.1.code
      (fun i => (prev _ (hx (first i)) _ ((xi (first i)).charge (stride M))).relax
        (m:=n+stride M+stride M*work py+stride M*span inner) (by omega))
      bes.2 (by omega) (by omega)
    refine ⟨⟨fin.1.code.widen ?_,(together prev fin.1.saved).relax ?_⟩,
      fun i => (fin.2 i).relax ?_⟩
    · rw [spent_join,spent_join]
      exact spent_mono _ _ (by omega)
    · omega
    · omega

end ThinMatmul.RawPort.Repair
