import PlaceLimit
import WindowPoint

/-! A physical wire can be tested without looking up the transform
orders. For a returned dot, all three slot coordinates are in the
live box before the residue test. The remainders in slotEval therefore
disappear, and the final extension changes no ordinal. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open IntegralAlgebra
open PackedRestriction (Slot Dimensions Row Eval Wire)
open BodyColumns (Ready)
open ThinMatmul.ChainRows.Prefix.HistoryCost.Mask (Word slotBound)
variable {P A L R : Dimensions} {B H N K C d : ℕ}

private def choose (a : Fin 3) (u : Slot) : Slot :=
  if a = 0 then (u.1,u.2.2,u.2.1)
  else if a = 1 then (u.2.1,u.1,u.2.2)
  else (u.2.2,u.2.1,u.1)

def atPoint (d : ℕ) (pos : ∀ i j, j < d → 0 < P i j)
    (cap : PackedReserve.Within d P R) (a : Fin 3) (u : Slot) :=
  let w := choose a u
  spot w.1 w.2.1 w.2.2 d P R pos cap

def line {U : ℕ → ℕ} (c : ℕ → ℕ) (f : Row) : (d : ℕ) → Eval U d → Invoice Bool
  | 0,_ => ⟨true,2⟩
  | i+1,z =>
    let b := line c f i z.1
    let t := Word.put (f i)
    let y := Word.put (z.2.val:ℤ)
    ⟨b.value && decide (t.val.toNat = z.2.val),b.bits+c i+8*(t.size+y.size+6)^2⟩

theorem line_eq {U V : ℕ → ℕ} (c : ℕ → ℕ) (f : Row) (d : ℕ)
    (pos : ∀ i, i < d → 0 < U i) (room : ∀ i, i < d → U i ≤ V i)
    (hf : ∀ i, i < d → (f i).toNat < U i) (z : Eval V d) :
    (line c f d z).value = true ↔ PackedReserve.extend d room (slotEval U f d pos) = z := by
  induction d with
  | zero => cases z; exact iff_of_true rfl rfl
  | succ d ih =>
    obtain ⟨z,t⟩ := z
    have p := fun i (h : i < d) => pos i (Nat.lt_succ_of_lt h)
    have r := fun i (h : i < d) => room i (Nat.lt_succ_of_lt h)
    have f' := fun i (h : i < d) => hf i (Nat.lt_succ_of_lt h)
    simp only [line,Bool.and_eq_true,Word.put,ih p r f',PackedReserve.extend,slotEval,
      Prod.mk.injEq,Fin.ext_iff,Fin.val_castLE,Nat.mod_eq_of_lt (hf d (Nat.lt_succ_self _))]
    exact and_congr Iff.rfl ⟨of_decide_eq_true, fun e => decide_eq_true e⟩

def scan (c : ℕ → ℕ) (a : Fin 3) (u : Slot) (z : Wire R d) : Invoice Bool :=
  let w := choose a u
  let i := line c w.1 d z.1
  let j := line c w.2.1 d z.2.1
  let k := line c w.2.2 d z.2.2
  ⟨i.value && (j.value && k.value),i.bits+j.bits+k.bits+12⟩

theorem scan_eq (c : ℕ → ℕ) (pos : ∀ i j, j < d → 0 < P i j)
    (room : Ready.Room A L P d) (cap : PackedReserve.Within d P R) (a : Fin 3)
    (u : Slot) (hu : Ready.valid d A L a u) (z : Wire R d) :
    (scan c a u z).value = true ↔ atPoint d pos cap a u = z := by
  obtain ⟨x,y,w⟩ := z
  have t := room.first a u hu
  have s := room.second a u hu
  have r := room.third a u hu
  have ord : (∀ i, i < d → ((choose a u).1 i).toNat < P 0 i) ∧
      (∀ i, i < d → ((choose a u).2.1 i).toNat < P 1 i) ∧
      (∀ i, i < d → ((choose a u).2.2 i).toNat < P 2 i) := by
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
    · exact ⟨t,r,s⟩
    · exact ⟨s,t,r⟩
    · exact ⟨r,s,t⟩
  simp only [scan,atPoint,spot,PackedReserve.embed,Bool.and_eq_true,Prod.mk.injEq,
    line_eq c _ _ (pos 0) (cap 0) ord.1,line_eq c _ _ (pos 1) (cap 1) ord.2.1,
    line_eq c _ _ (pos 2) (cap 2) ord.2.2]

def lineFee (d C H K : ℕ) := 2+d*(C+8*(H+1+(K+1)+6)^2)

theorem line_cost {U : ℕ → ℕ} (c : ℕ → ℕ) (f : Row) (d : ℕ)
    (hc : ∀ i, c i ≤ C) (hf : ∀ i, (f i).natAbs ≤ 2^H)
    (hU : ∀ i, U i ≤ 2^K) (z : Eval U d) :
    (line c f d z).bits ≤ lineFee d C H K := by
  induction d with
  | zero => simp [line,lineFee]
  | succ d ih =>
    have e := Word.put_size (hf d)
    have q : ((z.2.val:ℤ)).natAbs ≤ 2^K := z.2.isLt.le.trans (hU d)
    have u := Word.put_size q
    have t := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add e u) 6) 2)
    have base := ih z.1
    have := hc d
    simp only [line,lineFee,Nat.succ_mul] at base ⊢
    omega

def fee (d C H K : ℕ) := 3*lineFee d C H K+12

theorem scan_cost (c : ℕ → ℕ) (a : Fin 3) (u : Slot) (z : Wire R d)
    (hc : ∀ i, c i ≤ C) (hu : slotBound H u) (hr : ∀ i j, R i j ≤ 2^K) :
    (scan c a u z).bits ≤ fee d C H K := by
  have sw : slotBound H (choose a u) := by
    intro i
    have e := hu i
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
    · exact ⟨e.1,e.2.2,e.2.1⟩
    · exact ⟨e.2.1,e.1,e.2.2⟩
    · exact ⟨e.2.2,e.2.1,e.1⟩
  have t := line_cost c _ _ hc (fun i => (sw i).1) (hr 0) z.1
  have s := line_cost c _ _ hc (fun i => (sw i).2.1) (hr 1) z.2.1
  have r := line_cost c _ _ hc (fun i => (sw i).2.2) (hr 2) z.2.2
  simp only [scan,fee]
  omega

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
