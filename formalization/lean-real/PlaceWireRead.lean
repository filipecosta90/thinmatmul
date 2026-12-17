import PlaceWireReturn
import PlaceWireCost

/-! Ratios in the returned boxes are computed by scanning the public
digits of the selected history. No lookup in the list of returning
coordinates is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open LiveCap.Computed.Unrank
open PackedHistory (Batch History all)
open PackedRestriction (Row box)
open SingleRun (radix)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (inputWidth)
open Population (ell)
variable {S B N d n k X : ℕ} {l : List Batch}

theorem log_le {x u : ℕ} (e : x ≤ 2^u) : x.log2 ≤ u := by
  by_cases h : x = 0
  · rw [h]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr
    (e.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem log_mono {x y : ℕ} (e : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases h : x = 0
  · rw [h]; exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt h).mpr (e.trans_lt Nat.lt_log2_self))

def nextFee (S X : ℕ) :=
   2*((6*S+2)*(S+S+1)^2) + 12*(X+S+8)^2

theorem histories_le (l : List Batch) (hs : mass l ≤ S) (hk : k.log2 ≤ X) :
    (histories l k).value.1 ≤ k ∧
    (histories l k).bits ≤ X+4+l.length*nextFee S X := by
  induction l with
  | nil => simp [histories]; exact hk
  | cons b l ih =>
    change b.s + mass l ≤ S at hs
    obtain ⟨v,t⟩ := ih (by omega)
    obtain ⟨a,c⟩ := rise_cost _ _ b.fit
    have live : tariff (rise b.s b.k) ≤ (6*S+2)*(S+S+1)^2 :=
      Nat.mul_le_mul (by have := b.fit;omega) (Nat.pow_le_pow_left
        (by have := log_le c;omega) _)
    have e : (rise b.s b.k).value.log2 ≤ S := by
      rw [rise_eq]; exact (log_le (PackedHistory.bin_le ..)).trans (by omega)
    have f := (log_mono v).trans hk
    have u : divPrice (histories l k).value.1 (rise b.s b.k).value ≤ 12*(X+S+8)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    refine ⟨(Nat.div_le_self ..).trans v,?_⟩
    rw [histories,List.length_cons,Nat.succ_mul l.length]
    dsimp only
    unfold nextFee at t ⊢
    omega

def radixFee (H N S : ℕ) :=
  N*Mask.sliceFee H S+1 + 24*(N+H+12)^3

def dimension (n : ℕ) (x : History l) (a : Fin 3) (i : ℕ) : Invoice ℕ :=
  let z := Mask.read (radix n) a i x
  let c := z.value.length
  let t := 40*ell n*c
  let e := if c = 0 then 0 else if a = 0 then t-20*ell n else t+20*ell n
  ⟨2^e,z.bits+24*(c+t+40*ell n+12)^3⟩

theorem dimension_eq (n : ℕ) (x : History l) (a : Fin 3) (i : ℕ) :
    (dimension n x a i).value = SingleRun.right n l a i := by
  simp only [dimension,Mask.read_eq,PackedHistory.stream_length,SingleRun.right]
  split
  · simp
  split
  · rfl
  rw [SingleRun.left,PackedRestriction.sizes,pow_add,radix,← pow_mul]

theorem dimension_fee (n : ℕ) (x : History l) (a : Fin 3) (i : ℕ) (hl : l.length ≤ N)
    (hs : mass l ≤ S) :
    (dimension n x a i).bits ≤ radixFee (inputWidth n N) N S := by
  have t := Mask.read_le (SingleRun.radix_size n).1 (Mask.radix_fit n N) x a i hs
  have ct : (Mask.read (radix n) a i x).value.length ≤ N := by
    rw [Mask.read_eq,PackedHistory.stream_length]
    exact List.countP_le_length.trans hl
  have m := Nat.mul_le_mul_left (40*ell n) ct
  exact Nat.add_le_add (t.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1))
    (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (by unfold inputWidth;omega) _))

def boxes (L : ℕ → Invoice ℕ) : ℕ → ℕ → Invoice (ℕ × Row)
  | 0,i => ⟨(i,fun _ => 0),i.log2+4⟩
  | d+1,i =>
    let z := L d
    let t := boxes L d (i/z.value)
    ⟨(t.value.1,PackedRestriction.put d t.value.2 (i%z.value)),t.bits+z.bits+divPrice i z.value⟩

theorem boxes_eq (L : ℕ → Invoice ℕ) (f : ℕ → ℕ) (ok : ∀ i, (L i).value = f i) (d k : ℕ) :
    (boxes L d k).value = (boxRead f d k).value := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp only [boxes,boxRead,ok,ih]

def dotFee (H N S X : ℕ) :=
  X+4+S*(radixFee H N S+12*(X+H+8)^2)

theorem boxes_cost (n : ℕ) (x : History l) (a : Fin 3) (hl : l.length ≤ N)
    (hs : mass l ≤ S) (cap : d ≤ S) (hk : k.log2 ≤ X) :
    (boxes (dimension n x a) d k).bits ≤ dotFee (inputWidth n N) N S X := by
  let H := inputWidth n N
  suffices q : (boxes (dimension n x a) d k).bits ≤
      X+4 + d*(radixFee H N S+12*(X+H+8)^2) from
    q.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) _)
  induction d generalizing k with
  | zero => simp only [boxes,Nat.zero_mul,Nat.add_zero];omega
  | succ d ih =>
    have fee := dimension_fee n x a d hl hs
    have u : (dimension n x a d).value.log2 ≤ H :=
      log_le ((dimension_eq ..).le.trans (Mask.right_fit n a d hl))
    have prev := ih (by omega) ((log_mono (Nat.div_le_self k (dimension n x a d).value)).trans hk)
    have div : divPrice k (dimension n x a d).value ≤ 12*(X+H+8)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    rw [boxes,Nat.succ_mul d]
    dsimp only
    unfold H at *
    omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
