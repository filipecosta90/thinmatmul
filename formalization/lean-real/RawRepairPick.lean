import RawRepairRun

/-! The mask, sampler rows and list of symbols are finite inputs after
the packet tests. Even without random access a selector can traverse the
two tables and compare the sampled index at every candidate symbol. -/
set_option maxHeartbeats 600000
namespace ThinMatmul.RawPort.Repair
open Transpose GroupedRect PlainPacket PlainPacket.Computed PacketPeeling
open PacketRecovery RecursivePacket
universe u
variable {K : Type u} [Lean.Grind.CommRing K] {U J : Type} {M H : ℕ}

open Sampler PacketExpansion
variable {d D w : ℕ}

def probe {X : Type} (l : List X) (i : ℕ) (hi : i < l.length) :
    Address (l[i]'hi) (4*(i+1)) := by
  match l,i with
  | [],_ => exact False.elim (by simp at hi)
  | x::_,0 => exact ⟨(x,4),rfl,by change 4 ≤ 4; decide⟩
  | _::l,i+1 =>
    have h : i < l.length := by simpa using hi
    let z := probe l i h
    exact (z.charge 4).relax (by omega)

variable (sample : ℕ → List (Fin (4*w))) (hs : ∀ p < d, (sample p).length = D)
    (good : ℕ → Bool)

/-- Finite materialization of a table. The caller supplies its rows.
The linked-list scan charges four operations for each crossed cell. -/
def Table {X : Type} (f : ℕ → X) (d : ℕ) :=
  {l : List X // l = List.ofFn (fun j : Fin d => f j.val)}

def table {X : Type} (f : ℕ → X) (d : ℕ) : Table f d :=
  ⟨List.ofFn fun j : Fin d => f j.val,rfl⟩

def readAt {X : Type} {f : ℕ → X} (r : Table f d) (i : Fin d) :
    Address (f i.val) (4*(i.val+1)) :=
  (probe r.val i.val (by simp [r.property])).replace (by simp [r.property])

def sampleAt (data : Table sample d) (s : Symbol d D) (dd : d ≤ M) (dd' : D ≤ M) :
    Address (position sample hs s) (16*(M+1)) := by
  let r := readAt data s.1
  have len : s.2.val < r.raw.1.length := by rw [r.hit,hs _ s.1.isLt];exact s.2.isLt
  let i := probe r.raw.1 s.2.val len
  refine ⟨(i.raw.1, r.raw.2+i.raw.2+4),i.hit.trans ?_,?_⟩
  · unfold position
    exact List.getElem_of_eq r.hit len
  · dsimp only
    have := r.fee
    have := i.fee
    omega

def findPrice (M len : ℕ) := len*stride M+8

def seek (data : Table sample d) (mask : Table good d) (i : Fin (4*w)) (l : List (Symbol d D)) (dd : d ≤ M) (dd' : D ≤ M)
    (ww : w ≤ M) :
    Address (l.find? (fun s => good s.1.val && decide (position sample hs s = i)))
      (findPrice M l.length) := by
  match l with
  | [] => exact ⟨(none,8),rfl,by simp [findPrice]⟩
  | s::l =>
    let z := readAt mask s.1
    let k := sampleAt sample hs data s dd dd'
    let e := equal k.raw.1.val i.val
    let fee := z.raw.2+k.raw.2+e.2+16
    have f : fee ≤ stride M := by
      have a := z.fee
      have b := k.fee
      have c : e.2 ≤ 4*(k.raw.1.val+1) := (equal_ok ..).2
      unfold fee stride
      omega
    have yes : (z.raw.1 && e.1) = (good s.1.val && decide (position sample hs s = i)) := by
      rw [z.hit]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [e,(equal_ok ..).1,k.hit,decide_eq_true_eq,Fin.val_inj]
    rw [List.find?_cons,← yes]
    if h : (z.raw.1 && e.1) then
      rw [h]
      exact ⟨(some s,fee),rfl, by simp only [findPrice,List.length_cons,Nat.succ_mul];omega⟩
    else
      rw [Bool.eq_false_iff.mpr h]
      exact ((seek data mask i l dd dd' ww).charge fee).relax (by
        simp only [findPrice,List.length_cons,Nat.succ_mul];omega)

def lookupPrice (M : ℕ) := findPrice M (M*M) + stride M

def lookup (data : Table sample d) (mask : Table good d) (i : Fin (4*w)) (hd : 0 < d) (hD : 0 < D) (dd : d ≤ M)
    (dd' : D ≤ M) (ww : w ≤ M) :
    Address (masked_input (K:=K) good (Greedy.pickAt sample hs hd hD good i)).val (lookupPrice M) := by
  let p := seek sample hs good data mask i (symbols d D).entries dd dd' ww
  let s : Symbol d D := p.raw.1.getD (⟨0,hd⟩,⟨0,hD⟩)
  let z := readAt mask s.1
  have f : p.raw.2 + z.raw.2 + 8 ≤ lookupPrice M := by
    have a : p.raw.2 ≤ findPrice M (M*M) := by
      apply p.fee.trans
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_right
      change (symbols d D).size ≤ _
      rw [symbols,Schedule.size_pair,Schedule.size_fin,Schedule.size_fin]
      exact Nat.mul_le_mul dd dd'
    have b := z.fee
    unfold lookupPrice stride
    omega
  have e : s = Greedy.pickAt sample hs hd hD good i := by unfold s;rw [p.hit];rfl
  let tag : Symbol d D ⊕ Unit := if z.raw.1 then .inl s else .inr ()
  refine ⟨(tag,p.raw.2+z.raw.2+8),?_,f⟩
  change tag = _
  unfold tag
  rw [z.hit,←e]
  by_cases hit : good s.1.val = true <;> simp [masked_input,hit]

end ThinMatmul.RawPort.Repair
