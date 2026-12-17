import ThreeRun
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# The packed first input has at least as many slots as target coordinates

A fixed output column recovers every coordinate of the first input from
the first leg of a tensor restriction. This argument is valid over a
nontrivial commutative ring, including the Fourier localization used in
the three-run construction. No domain assumption or complex embedding
is needed.
-/
namespace ThinMatmul.BudgetTransfer
open MultiTensor ScanCircuit
open GroupedRect.Combine (blocks blocks_nd)
open OuterBlocks (simultaneous)
noncomputable section
variable {μ : ℕ} {plain : Bool}

@[instance_reducible] private def forRank (R : Type) [Lean.Grind.CommRing R] : CommRing R where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := Neg.neg
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc := Lean.Grind.Semiring.add_assoc
  add_comm := Lean.Grind.Semiring.add_comm
  add_zero := Lean.Grind.Semiring.add_zero
  zero_add := fun x => (Lean.Grind.Semiring.add_comm _ x).trans (Lean.Grind.Semiring.add_zero x)
  sub_eq_add_neg := Lean.Grind.Ring.sub_eq_add_neg
  mul_assoc := Lean.Grind.Semiring.mul_assoc
  mul_comm := Lean.Grind.CommSemiring.mul_comm
  mul_one := Lean.Grind.Semiring.mul_one
  one_mul := Lean.Grind.Semiring.one_mul
  zero_mul := Lean.Grind.Semiring.zero_mul
  mul_zero := Lean.Grind.Semiring.mul_zero
  left_distrib := Lean.Grind.Semiring.left_distrib
  right_distrib := Lean.Grind.Semiring.right_distrib
  neg_add_cancel := Lean.Grind.Ring.neg_add_cancel

variable {R : Type} [Lean.Grind.CommRing R] {I x y k : ℕ}

private theorem cardinality {U V : Type} [DecidableEq V] (src : List U)
    (out : List V) (nd : out.Nodup) (f g : V → U → R) (unit : (0:R) ≠ 1)
    (ok : ∀ i j, sumOn src (fun u => f i u * g j u) = delta i j) :
    out.length ≤ src.length := by
  let _ : CommRing R := forRank R
  let _ : Nontrivial R := ⟨0,1,unit⟩
  let A : Matrix (Fin src.length) (Fin out.length) R :=
    Matrix.of fun t i => g (out.get i) (src.get t)
  let B : Matrix (Fin out.length) (Fin src.length) R :=
    Matrix.of fun j t => f (out.get j) (src.get t)
  apply rankCondition_iff_matrix.mp (inferInstanceAs (RankCondition R)) _ _ A B
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  have h := ok (out.get i) (out.get j)
  rw [← MultiTerminal.get_sum,sumOn,← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange] at h
  have iff : out.get i = out.get j ↔ i = j :=
    ⟨fun e => Fin.ext (nd.getElem_inj.mp e), fun e => congrArg out.get e⟩
  change _ = (if _ then (1:R) else 0)
  simp only [delta,iff] at h
  exact h

private def dual (A : Tensor R) (y : A.Y → R) (z : A.Z → R) (a : A.X) :=
  sumOn A.ys fun b => sumOn A.zs fun c => A.coeff a b c * (y b * z c)

private theorem extract (A : Tensor R) (x : A.X → R) (y : A.Y → R) (z : A.Z → R) :
    sumOn A.xs (fun a => x a * dual A y z a) = A.form x y z := by
  apply congr_sum
  intro a _
  rw [dual,MultiTensor.mul_sum]
  apply congr_sum
  intro b _
  rw [MultiTensor.mul_sum]
  apply congr_sum
  intro c _
  rw [Lean.Grind.Semiring.mul_assoc (x a) (y b),
    ← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (x a),
    Lean.Grind.Semiring.mul_assoc]

/-- The left leg of any simultaneous matrix product restriction
must accommodate all entries, even over a ring with zero divisors. -/
theorem left_size {A : Tensor R} (T : Restriction A (simultaneous R I x y k))
    (unit : (0:R) ≠ 1) (hk : 0 < k) :
    I * (x*y) ≤ A.xs.length := by
  let c : Fin k := ⟨0,hk⟩
  let b : GroupedRect.Combine.Block I x y → GroupedRect.Combine.Block I y k := fun j => (j.1,j.2.2,c)
  let z : GroupedRect.Combine.Block I x y → GroupedRect.Combine.Block I x k := fun j => (j.1,j.2.1,c)
  have len : (blocks I x y).entries.length = I*(x*y) := GroupedCopies.rows (z:=k)
  rw [← len]
  refine cardinality A.xs _ blocks_nd T.maps.left
    (fun j => dual A (T.maps.right (b j)) (T.maps.out (z j))) unit ?_
  intro i j
  rw [extract,T.valid i ((blocks I x y).covers _) (b j) ((blocks I y k).covers _)
    (z j) ((blocks I x k).covers _)]
  by_cases hi : i.1 = j.1 <;> by_cases hx : i.2.1 = j.2.1 <;> by_cases hy : i.2.2 = j.2.2 <;>
    simp [simultaneous,Tensor.prod,diag,OuterBlocks.matrix,b,z,delta,Prod.ext_iff,hi,hx,hy,
      Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,Lean.Grind.Semiring.one_mul]

open IntegralAlgebra SmoothOrders PackedFourier
open MultiState (rootX)
open PackedBranch (config)
open RunLoans (final finalArea initialSlots paddedSlots)
open SingleRun (Three)
variable {n d C m : ℕ} {a : Three n d μ}

private theorem nonzero (hm : 0 < m) : (0:K hm) ≠ 1 := by
  intro h
  have eq : (hom hm).map 0 = (hom hm).map 1 := by rw [(hom hm).zero,(hom hm).one,h]
  have same : (tower m).D.embed 0 = (tower m).D.embed 1 := (extension hm).inj eq
  have e := congrArg ((tower m).D.coord (tower m).D.index) same
  rw [(tower m).D.retract,(tower m).D.retract] at e
  exact zero_ne_one e

private theorem start_size (R : Type) [Lean.Grind.CommRing R] (n C d u v : ℕ)
    (eq : u+v+1 = 2^n) :
    ((config (entries C n d) (RunLoans.initial C d)
      (fun _ : Fin (2*d) => rootX u v)).tensor R).xs.length =
      SingleRun.Spare.initial C n d * 2^(2*C*d)*2^(2*n*d) := by
  simp only [MultiState.Config.tensor,MultiState.schedule,config,rootX,
    PackedDigit.cross_length,List.length_finRange,BatchRestriction.axes_length,
    Function.comp_def,List.ofFn_const,List.prod_replicate_nat,eq,RunLoans.initial]
  rw [← pow_mul,show 2*n*d = n*(2*d) by ac_rfl,show 2*C*d = C*d+C*d by ring,pow_add]
  unfold entries SingleRun.Spare.initial
  ac_rfl

/-- The realized restriction alone bounds the output area by the exact
root area. In particular no estimate on the padded size is used. -/
theorem area_of_realization (path : ClockPlan.Realization a) (paid : RunLoans.CoreResult C a) : finalArea C a ≤
    SingleRun.Spare.initial C n d * 2^(2*C*d) * 2^(2*n*d) := by
  let b := path.built
  obtain ⟨m,w,spec,_⟩ := three_run_orders a b.hn b.hm b.hd b.hu
  have hn := b.hn
  let j : choices n := ⟨2,Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩⟩
  let r := spec j
  let q := b.path.play (by omega)
    (fun _ h => (a.each (by omega) b.hm b.hd b.hu (b.agrees ▸ h)).1)
    (fun l h => padded_group r l (b.agrees ▸ h)) (entries C n d) (RunLoans.initial C d)
  let v := Prepared.balance paid path.matchJobs
  have copies : actualCopies C a ≤ SingleRun.run n (entries C n d)
      (trace (path.ts++path.us++path.vs)) := by rw [b.agrees]; exact le_rfl
  let T := q.thenDo (terminal _ copies (v 1) (v 2) (v 0) b.live)
  have e := left_size T (nonzero r.1) paid.1.kp
  rw [finalArea,Nat.mul_assoc,← start_size (K r.1) n C d path.y path.u path.size]
  exact e

namespace Packed
variable (p : Packed C a plain)
include p

theorem lower_core : finalArea C a ≤
    SingleRun.Spare.initial C n d * 2^(2*C*d) * 2^(2*n*d) :=
  area_of_realization p.path p.paid

/-- The input layout before any Fourier padding or spare shear rows. -/
theorem lower : finalArea C a ≤ initialSlots C n d := by
  let b := p.path.built
  have hn := b.hn
  have hk := p.enough
  have e := (SingleRun.Spare.three_runs a (by omega) b.hm b.hd b.hu
    (show 10504 ≤ C by omega)).2.1
  exact p.lower_core.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))

theorem lower_pad {R : ℕ} (hr : 2^n ≤ R) :
    finalArea C a ≤ paddedSlots C n d R := by
  refine p.lower.trans ?_
  rw [initialSlots,paddedSlots,SingleRun.Spare.reserved,
    show 2*n*d = n*(2*d) by ac_rfl,pow_mul 2 n (2*d)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.le_succ _) _))) (Nat.pow_le_pow_left hr _)

open ShortListScale

omit p
variable {t : Three n d 0}
variable (q₀ : Packed C t)
include q₀

/-- The padded left input loses between zero and 20002 Φ(n) bits. -/
theorem log_loss {R : ℕ} (lo : 2^n ≤ R) (hi : R ≤ reservation n (2^n)) :
    Real.logb 2 ((paddedSlots C n d R:ℝ) / finalArea C t) ∈
      Set.Icc 0 (20002*(Φ n:ℝ)) := by
  have pos : 0 < finalArea C t :=
    Nat.mul_pos (Nat.mul_pos q₀.counts.1 q₀.paid.1.xp) q₀.paid.1.yp
  have cap : n^20*R ≤ (n^20+1)*2^n := by
    refine (Nat.mul_le_mul_left _ hi).trans ?_
    rw [reservation,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_comm _ (_ / _)]
    exact Nat.add_le_add_left (Nat.div_mul_le_self ..) _
  have low : (1:ℝ) ≤ (paddedSlots C n d R:ℝ) / finalArea C t := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast q₀.lower_pad lo
  have high : (paddedSlots C n d R:ℝ) / finalArea C t ≤ 2^(20002*Φ n) := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast q₀.pad cap
  have base : (1:ℝ) < 2 := by norm_num
  have ok := (zero_lt_one.trans_le low)
  have s := (Real.logb_le_logb base zero_lt_one ok).mpr low
  have t := (Real.logb_le_logb base ok (by positivity)).mpr high
  rw [Real.logb_one] at s
  rw [Real.logb_pow,show Real.logb 2 2 = 1 by
    rw [Real.logb,div_self (Real.log_pos base).ne'],mul_one] at t
  exact ⟨s,by exact_mod_cast t⟩

theorem order_loss {H q : ℕ} {w : needed n t.lists → ℕ}
    (r : Reserved n H (lengthAt n t.lists) q m w) :
    Real.logb 2 ((paddedSlots C n d (paddedAt w (2^n)):ℝ) / finalArea C t) ∈
      Set.Icc 0 (20002*(Φ n:ℝ)) := by
  have e := cap_order r (t:=2^n) (.inl (by simp [needed]))
  exact q₀.log_loss e.1 e.2.1

end Packed
end
end ThinMatmul.BudgetTransfer
