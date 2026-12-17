import PlainPacketRepair
import StraightUniformPacket

/-! A greedy repair may stop before every erasure is corrected. Even in
this case every subtraction is charged to an edge of a check that is used
only once. Thus the same compiler works on every mask. -/
set_option autoImplicit false
namespace ThinMatmul.Sampler.Greedy
open PacketPeeling RecursivePacket
variable {I C : Type} [DecidableEq I]
variable (G : C → List I) (checks : List C) (lost : C → Bool)

theorem partial_peels (k n : Nat) (s : List I) :
    let v := solve G checks lost k n s
    Peels G checks lost s v.2 v.1 := by
  induction n generalizing s with
  | zero => exact .stop _
  | succ n ih =>
    rw [solve]
    split
    · exact .stop _
    split
    · exact .stop _
    · rename_i c hit
      split
      · rename_i i e
        have ok := List.find?_some hit
        simp only [usableAt,Bool.and_eq_true,Bool.not_eq_true'] at ok
        exact .repair (List.mem_of_find?_eq_some hit) ok.1 e (ih _)
      · exact .stop _

theorem any_cost {m : Nat} (layer : Layer G checks m) (k : Nat) (s : List I) :
    work (repair G checks lost k s).2 ≤ 16*m :=
  Nat.le_trans (work_le G checks lost (partial_peels G checks lost k s.length s))
    (Nat.le_trans (potential_le G checks s) layer.edges)

theorem plan_cost {w : Nat} (c : Code w) (holes : Fin (4*w) → Bool) :
    (plan c holes).cost ≤ 96*w := by
  induction c with
  | one => simp [plan,Plan.cost]
  | @join n inner A B ha hb ih =>
    have cy := any_cost B _ (holes ∘ last) hb ((2*n+767)/768)
      ((List.finRange (4*n)).filter (holes ∘ middle))
    have cx := any_cost A _ (fun _ => false) ha 1
      ((List.finRange (2*n)).filter (holes ∘ first))
    rw [plan,Plan.cost]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add cy (ih _)) cx) (by omega)

end ThinMatmul.Sampler.Greedy

namespace ThinMatmul.PlainPacket.Computed
open Lean.Grind Std Transpose PacketRecovery Sampler PacketExpansion
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [CommRing A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] [DecidableLE A] {K : Type u} [CommRing K] {γ R : A} {d D k : Nat}

def decoded (f : Greedy.Format d D k) (hd : 0 < d) (hD : 0 < D)
    (hk : k ≤ d) (ample : 2304*d ≤ D*k) (good : Nat → Bool) :
    {N : Network K (Symbol d D) (Fin f.w) // Clean N.gates ∧
      N.cost ≤ 2*(symbols d D).size ∧
      ∀ x, N.eval x = decode (Greedy.decoder _ f.length hd hD f.c good) good x} := by
  let lost := fun i => decide (i ∈ holes f.sample d good)
  let q := Greedy.plan f.c lost
  let pick := Greedy.pickAt f.sample f.length hd hD good
  let out := repair (K := K) q pick good
  refine ⟨out.val,out.property.1,?_,out.property.2.2⟩
  have space : 2304*f.w ≤ (symbols d D).size := by
    rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin,Nat.mul_comm d]
    exact Nat.le_trans (Nat.mul_le_mul_left _ f.small)
      (Nat.le_trans ample (Nat.mul_le_mul_left _ hk))
  have work : q.cost ≤ 96*f.w := Greedy.plan_cost f.c lost
  exact Nat.le_trans out.property.2.1 (by omega)

def sparse (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) (good : Nat → Bool) :
    let c := Greedy.weighted K pos hγ hd
    {N : Network K (Symbol d c.D) (Fin c.w) // Clean N.gates ∧
      N.cost ≤ 2*(symbols d c.D).size ∧
      ∀ x, N.eval x = decode (c.C good) good x} := by
  have h := Greedy.count_spec pos hγ hd
  have z := WeightedScan.packet_size pos hγ h.1 h.2.1 h.2.2.1
  exact decoded (Greedy.format h.1 h.2.1 z.2.1) hd z.1 h.2.1 z.2.1 good

def construct (ok : K → Prop) (pos : 0 < γ) (hγ : γ ≤ R) (hd : 0 < d) :
    Σ c : WeightedScan.Code K γ R d, ∀ good : Nat → Bool,
      {N : Network K (Symbol d c.D) (Fin c.w) // BoundedBank.Allowed ok N.gates ∧
        N.cost ≤ 2*(c.w*(symbols d c.D).size*2) ∧
        ∀ x, N.eval x = decode (c.C good) good x} := by
  let c := Greedy.weighted K pos hγ hd
  refine ⟨c,fun good => ?_⟩
  let out := sparse (K:=K) pos hγ hd good
  refine ⟨out.val,fun a i h => False.elim (out.property.1 a i h),?_,out.property.2.2⟩
  have price : out.val.cost ≤ 2*(symbols d c.D).size := out.property.2.1
  have := Nat.le_mul_of_pos_left (symbols d c.D).size c.pos
  omega

end ThinMatmul.PlainPacket.Computed
