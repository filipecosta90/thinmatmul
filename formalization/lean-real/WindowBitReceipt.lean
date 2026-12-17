import WindowBitPayload

/-! The receipt includes one bit per emitted bit in the numeric payload,
in addition to the probes for building the finite sparse tables. Their
shape and addresses remain in the ordinary certified tables. -/
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1850000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralAlgebra SmoothOrders SingleRun ShortListScale IntegerChoice
open RunLoans
open Cascade.Compile (Poly)
open IntegralAlgebra.Recover.Bits (signed Codec Word)
open private page_small viewOf stamp stamp_ok value from WindowReceipt
variable {I x y k m n d N D L C t M : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (i : choices n)

def Payload.codec (M : ℕ) := (signed (M*M+M)).many

def Data.signedBits (a : Data I x y k m) (M : ℕ) := (Payload.codec M).send a.payload

def bitLimit (C D N : ℕ) :=
  let M := viewBase C D N
  viewLimit C D N + ((3*Payload.cellLimit M + M*(M*2))*(M*M+M+2+1)+1)

theorem bitLimit_poly (C D : ℕ) : Poly (bitLimit C D) := by
  have h : Poly (viewBase C D) :=
    ((((Poly.constant 2).add ((Poly.constant C).mul Poly.linear)).add
      (Poly.linear.power C)).add (Poly.linear.power 2456)).add (regBound_poly C D)
  let c := Poly.constant
  let count := ((c 3).mul (h.mul (h.mul ((h.add (c 1)).mul h)))).add (h.mul (h.mul (c 2)))
  exact (viewLimit_poly C D).add
    ((count.mul ((((h.mul h).add h).add (c 2)).add (c 1))).add (c 1))

theorem pageBits_poly (C D : ℕ) : Poly (fun N => bitLimit C D (8*N)) := by
  obtain ⟨p,h⟩ := bitLimit_poly C D
  obtain ⟨r,g⟩ := ((((Poly.constant 8).mul Poly.linear).add (Poly.constant 2)).power p)
  exact ⟨r,fun N => (h (8*N)).trans (g N)⟩

private theorem payload_mpr {I' x' y' k' m' : ℕ}
    (e : {a : Data I x y k m // a.Valid n d C} = {a : Data I' x' y' k' m' // a.Valid n d C})
    (b : {a : Data I' x' y' k' m' // a.Valid n d C}) (ie : I = I') (xe : x = x')
    (ye : y = y') (ke : k = k') (me : m = m') :
    (e.mpr b).val.payload = b.val.payload := by
  subst I' x' y' k' m'
  rfl

private theorem stamp_payload
    (a : Data (actualCopies L (script hn d j)) (final L (script hn d j) 1)
      (final L (script hn d j) 2) (final L (script hn d j) 0) (IntegralPlain.chosen (script hn d j) i))
    (h : a.Valid n d (scaleCost L)) :
    (stamp i a h).val.payload = a.payload := by
  unfold stamp
  dsimp only [id]
  refine (payload_mpr _ _ rfl (side_eq L (script hn d j) 1)
    (side_eq L (script hn d j) 2) (side_eq L (script hn d j) 0) rfl).trans ?_
  refine payload_mpr _ _ rfl rfl rfl rfl ?_
  exact congrFun (get_record (primes n) (IntegralPlain.chosen (script hn d j))) i

private theorem exact_payload (w : View I x y k m) (p : w.Small M)
    (h : w.extract.Valid n d C) (cap : bitCap n C ≤ M) (lim : n^C ≤ M) :
    (Payload.codec M).Exact w.extract.payload ∧
      (w.extract.signedBits M).length ≤ (3*Payload.cellLimit M + M*(M*2))*(M*M+M+2+1)+1 := by
  refine ⟨Codec.exactMany _ (fun z hz =>
    Recover.Bits.signed_ok (w.values_height p h cap lim z hz)),?_⟩
  have len := (Codec.size (signed (M*M+M)) w.extract.payload (M*M+M+2)
    (fun z _ => (Recover.Bits.signed_size z _).le)).2
  exact len.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (w.values_length p)) _)

theorem Paid.numbered (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    let M := viewBase (scaleCost L) D (8*N)
    let b := (emit hl _ _ _ i u).val
    (Payload.codec M).Exact b.payload ∧
      (b.signedBits M).length ≤ (3*Payload.cellLimit M + M*(M*2))*(M*M+M+2+1)+1 := by
  let hd : Φ n ≤ depth a := (depthIndex a).property
  let hu : depth a ≤ n^5 := Nat.le_of_lt_succ (depthIndex a).val.isLt
  let g := h.job j.val j.property _ hd hu
  let w := viewOf hl hd hu g i u
  have valid : w.extract.Valid n (depth a) (scaleCost L) := by
    rw [show w.extract = _ from value hl hd hu g i u]
    exact render_valid hl hd hu g i u
  have cap : bitCap n (scaleCost L) ≤ (8*N)^(scaleCost L) := by
    have le := (Nat.pow_le_pow_right (by decide : 0 < 2)
      (hd.trans (Nat.le_mul_of_pos_left _ ((show 0 < 513 by decide).trans_le h.large)))).trans
        (page_budget h.large a)
    rw [bitCap,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left le _
  have lim := Nat.pow_le_pow_left (Sweep.room h.large hd (page_budget h.large a)).1 (scaleCost L)
  have goal := exact_payload w (page_small h hl deg j a i u) valid
    (cap.trans (by unfold viewBase;omega)) (lim.trans (by unfold viewBase;omega))
  have eq : (emit hl hd hu g i u).val.payload = w.extract.payload := by
    rw [← stamp_ok hl hd hu g i u,stamp_payload,← value hl hd hu g i u]
  dsimp only [Data.signedBits]
  erw [eq]
  exact goal


def Paid.bitReceipt (h : Paid n t L) (hl : 184921 ≤ L)
    (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
    (j : Aspect n t) (a : PageIndex n N) (i : choices n)
    (u : Kits hl (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)
      (h.job j.val j.property _ (depthIndex a).property (Nat.le_of_lt_succ (depthIndex a).val.isLt)) i) :
    {run : ({w : (metadata h.large (depth a) L j.val).Program i //
      w.Valid n (depth a) (scaleCost L)}) × ℕ //
      let M := viewBase (scaleCost L) D (8*N)
      run.1 = emit hl _ _ _ i u ∧
      run.2 = (h.receipt hl deg j a i u).val.2 + (run.1.val.signedBits M).length ∧
      run.2 ≤ bitLimit (scaleCost L) D (8*N) ∧
      ∀ tail : Word, (Payload.codec M).get (run.1.val.signedBits M ++ tail) =
        (run.1.val.payload,tail)} := by
  let r := h.receipt hl deg j a i u
  let M := viewBase (scaleCost L) D (8*N)
  let bytes := r.val.1.val.signedBits M
  have z : (Payload.codec M).Exact r.val.1.val.payload ∧
      (r.val.1.val.signedBits M).length ≤ (3*Payload.cellLimit M + M*(M*2))*(M*M+M+2+1)+1 := by
    rw [r.property.1]
    exact h.numbered hl deg j a i u
  exact ⟨(r.val.1,r.val.2+bytes.length),r.property.1,rfl,Nat.add_le_add r.property.2 z.2,z.1⟩

end ThinMatmul.BudgetTransfer.Flat
