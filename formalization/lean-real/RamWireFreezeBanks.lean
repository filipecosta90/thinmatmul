import RamWireFreezePorts

/-! The forward marginal's elementary registers are optional digits.
The reverse bank uses optional tagged pairs of input words and gate
positions. Charge actual bit writes and comparisons on both kinds
of registers, starting at the materialized port tables. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Straight Straight.Add Panel DisjointRecovery
variable {I O D : Type} {p d : ℕ}

def scanNumbered (α : Schedule D) (nd : α.entries.Nodup) (u : Physical.Port D) [DecidableEq D] :=
  numbered (digitNetwork α nd Int) u.option

theorem scan_fin (p : ℕ) :
    let α := Schedule.fin p
    let nd := List.nodup_finRange p
    let z := scanNumbered α nd (Physical.Port.fin p)
    z.1 = freeze (digitNetwork α nd Int) ∧ z.2 ≤ 2^19*(p+1)^3 := by
  let P := digitNetwork (Schedule.fin p) (List.nodup_finRange p) Int
  let u := (Physical.Port.fin p).option
  have e : (freeze P).size ≤ 3*p+1 := by
    rw [frozen_size]
    simp only [P,digitNetwork,Schedule.size_fin,List.length_map]
    simp only [Schedule.size,Schedule.fin,List.length_finRange,options,List.length_cons,
      List.length_map]
    omega
  have a : Test.allowance u+1 ≤ 128*(p+1) := by
    simp only [Test.allowance,u,Physical.Port.option_width,Physical.Port.option_price,
      Physical.Port.fin]
    omega
  refine ⟨numbered_eq P u,(numbered_bound P u e).trans ?_⟩
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 256 a)
    (Nat.pow_le_pow_left (by omega : 3*p+1+1 ≤ 4*(p+1)) 2)).trans
  exact le_of_eq (by ring)

section
variable [DecidableEq I] (s : Schedule I) (t : Schedule O)
  (hs : s.entries.Nodup) (ht : t.entries.Nodup) (P : Straight.Add I O)
  (u : Physical.Port I)

def transpose := numbered (Record.network s t hs ht P).transpose (u.record P.gates.length)

theorem transpose_ok :
    (transpose s t hs ht P u).1 = Bank.reversal s t hs ht P ∧
    (transpose s t hs ht P u).2 ≤ 256*(Test.allowance (u.record P.gates.length)+1)*
        (t.size + 2*P.gates.length+s.size+1)^2 := by
  let Q := (Record.network s t hs ht P).transpose
  refine ⟨numbered_eq Q (u.record P.gates.length),?_⟩
  exact numbered_bound Q (u.record P.gates.length) (Bank.size s t hs ht P).le

end

def wordPort (p d B : ℕ) :=
  (Physical.Port.fin B).pair ((Physical.Port.fin p).axis d)

theorem word_allowance (p d B n : ℕ) (hd : 0 < d) (many : d ≤ B)
    (hp : 0 < p) (le : n ≤ 1000000000*(B*p^d)) :
    Test.allowance ((wordPort p d B).record n)+1 ≤ 2^36*(B*p^d+1) := by
  have a : B ≤ B*p^d := Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)
  have b : d*p ≤ B*p^d := Nat.mul_le_mul many (Nat.le_self_pow hd.ne' _)
  simp only [Test.allowance,Physical.Port.record_width,Physical.Port.record_price,
    wordPort,Physical.Port.pair,Physical.Port.axis_width,Physical.Port.axis_price,Physical.Port.fin,
    mul_add,←mul_assoc, mul_one]
  norm_num
  nlinarith only [a,b,le,many,Nat.zero_le (B*p^d)]


section
variable (hd : 0 < d) (B : ℕ) (large : 16^8 ≤ (Schedule.fin p).size) (many : d ≤ B)

def flip (large : 16^8 ≤ (Schedule.fin p).size) (many : d ≤ B) :=
  let α := Schedule.fin p
  let nd := List.nodup_finRange p
  let l := marks α d B
  let x := (Bank.forward α nd hd B large many).1
  transpose (wordsSchedule α d B) (Schedule.fin l.length) (words_nd α B d nd)
    (List.nodup_finRange _) (x.select l.get) (wordPort p d B)

include large many in
theorem flip_ok :
    let α := Schedule.fin p
    let nd := List.nodup_finRange p
    let y := flip hd B large many
    y.1 = Bank.flipped α nd hd B large many ∧
    y.1.compile.route (marks α d B).get id = dualCode α nd hd B ∧
    y.2 ≤ 2^106*(B*p^d+1)^3 := by
  let α := Schedule.fin p
  let nd : α.entries.Nodup := List.nodup_finRange p
  let l := marks α d B
  let x := (Bank.forward α nd hd B large many).1
  have h := transpose_ok (wordsSchedule α d B) (Schedule.fin l.length) (words_nd α B d nd)
    (List.nodup_finRange _) (x.select l.get) (wordPort p d B)
  have eq : (flip hd B large many).1 = Bank.flipped α nd hd B large many := h.1
  refine ⟨eq,?_,h.2.trans ?_⟩
  · rw [eq]
    exact (Bank.flip_ok α nd hd B large many).1
  have a : α.size = p := Schedule.size_fin _
  have hp : 0 < p := by rw [Schedule.size_fin] at large;omega
  have cost : x.gates.length ≤ 1000000000*(B*p^d) := by
    rw [show x = digitCode α nd hd B from (Bank.forward_ok α nd hd B large many).1,
      ←mul_assoc]
    simpa only [a] using (digitCode_spec α nd hd B large many).1
  have b := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n:=d) (by decide : 0<8))) (extra_bound α large d)
  have m : l.length ≤ B*p^d := by
    simp only [l,marks,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,List.length_finRange]
    simpa only [a] using Nat.mul_le_mul_left B b
  rw [Schedule.size_fin, Bank.words,a,select_size]
  have e : l.length + 2*x.gates.length + B*p^d+1 ≤ 2^31*(B*p^d+1) := by omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 256 (word_allowance p d B _ hd many hp cost))
    (Nat.pow_le_pow_left e 2)).trans
  exact le_of_eq (by ring)

end
end ThinMatmul.WordRAM.Flat.Freeze
