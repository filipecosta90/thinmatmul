import ScanTensor
import Scans

set_option autoImplicit false

/-! A packet encoder can be shared by all tensor rows.
Each row needs only the packets at its own good cyclic starts. -/
namespace ThinMatmul.SharedScan
open PacketRecovery

structure Pack (d : ℕ) (χ : ℝ) where
  w : ℕ
  D : ℕ
  hw : 0 < w
  hd : d ≤ 8*w
  le : w ≤ d
  slots : (D : ℝ) ≤ 2305/χ
  E : Encoder w d D
  cost : E.cost ≤ 96*w
  decode : ∀ good : ℕ → Bool, ⌈χ*d⌉₊ ≤ (List.range d).countP good →
    ∃ (p : RecursivePacket.Plan w) (pick : Fin (4*w) → Symbol d D), p.cost ≤ 96*w ∧
      ∀ {K : Type} [CommRing K] (x : Fin w → K) (v : Symbol d D → K),
        (∀ s, good s.1.val = true → v s = E.eval x s) → p.eval (v ∘ pick) = x

theorem packets {χ : ℝ} {d : ℕ} (hc : 0 < χ) (hc1 : χ ≤ 1) (hd : 0 < d) :
    Nonempty (Pack d χ) := by
  obtain ⟨w,c,sample,hs,hw,ratio,le,_,dec⟩ := RecursivePacket.real_packets.{0} hc hc1 hd
  refine ⟨⟨w,⌈2304/χ⌉₊,hw,ratio,le,?_,c.sampled sample hs,c.sampled_cost sample hs,?_⟩⟩
  · apply (Nat.ceil_lt_add_one (show (0:ℝ) ≤ 2304/χ by positivity)).le.trans
    rw [le_div_iff₀ hc,add_mul,div_mul_cancel₀ _ hc.ne',one_mul]
    linarith
  · intro good h
    obtain ⟨p,pick,bound,ok⟩ := dec good h
    refine ⟨p,pick,bound,?_⟩
    intro K _ x v hv
    apply ok x v
    intro s good_s
    rw [hv s good_s,RecursivePacket.Code.sampled_eval]
    rfl

theorem Pack.recover {d m : ℕ} {I : Fin d → Type} {K : Type} [CommRing K] {χ : ℝ}
    (b : Pack d χ) (A : ∀ i, I i → Fin m → K) (r : ∀ i, I i)
    (good : ℕ → Bool) (h : ⌈χ*d⌉₊ ≤ (List.range d).countP good) :
    ∃ (p : RecursivePacket.Plan b.w) (pick : Fin (4*b.w) → Symbol d b.D), p.cost ≤ 96*b.w ∧
      ∀ (X : Fin b.w → (Fin d → Fin m) → K) (v : Symbol d b.D → K),
        (∀ s, good s.1.val = true → v s = evaluate A r (fun z => b.E.eval (fun j => X j z) s)) →
        p.eval (v ∘ pick) = fun j => evaluate A r (X j) := by
  obtain ⟨p,pick,bound,dec⟩ := b.decode good h
  refine ⟨p,pick,bound,?_⟩
  intro X v hv
  apply dec
  intro s hs
  exact (hv s hs).trans (b.E.commute (evaluate A r) (evaluate_zero A r) (evaluate_add A r) X s)

end ThinMatmul.SharedScan

/-! Group the input arrays into batches of a common width. At most
one batch requires zero padding, even when the last batch is empty. -/
namespace ThinMatmul.SharedScan

def batchCount (B w : ℕ) := B / w + 1

theorem batch_size {d B : ℕ} {χ : ℝ} (b : Pack d χ) (hB : d ≤ B) :
    B ≤ batchCount B b.w * b.w ∧ batchCount B b.w * b.w ≤ 2*B := by
  have hw := b.le.trans hB
  have rem := Nat.mod_lt B b.hw
  have eq := Nat.div_add_mod B b.w
  rw [batchCount, Nat.succ_mul, Nat.mul_comm (B / b.w)]
  omega

def batchInputs {B w : ℕ} {V : Type} [Zero V] (X : Fin B → V)
    (q : Fin (batchCount B w)) (j : Fin w) : V :=
  if h : q.val*w+j.val < B then X ⟨_,h⟩ else 0

theorem batch_read {B w : ℕ} {V : Type} [Zero V] (hw : 0 < w) (i : Fin B) :
    ∃ (q : Fin (batchCount B w)) (j : Fin w), ∀ X : Fin B → V, batchInputs X q j = X i := by
  have fit : i.val / w < batchCount B w :=
    Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
  refine ⟨⟨_,fit⟩,⟨_,Nat.mod_lt i.val hw⟩,?_⟩
  intro X
  have eq := Nat.div_add_mod i.val w
  rw [Nat.mul_comm w] at eq
  simp [batchInputs,eq]

end ThinMatmul.SharedScan
