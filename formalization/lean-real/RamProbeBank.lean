import RamProbePackets

/-! Cache a complete digit bank, including unused keys. Reversing the
bank for the right leg is implemented by the metered physical register
listing, with two reverse gates per forward gate. -/
namespace ThinMatmul.WordRAM.Flat.Bank
open Straight Panel
open Straight.Add DisjointRecovery
variable {I O D : Type} {d : ℕ}

theorem record_length (n j : ℕ) (g : List (Gate I)) :
    (Record.record n j g).length = 2*g.length := by
  induction g generalizing j with
  | nil => simp [Record.record]
  | cons a g ih =>
    rw [Record.record,List.length_append,ih,List.length_cons]
    change 2+_ = _
    omega

section
variable [DecidableEq I] (s : Schedule I) (t : Schedule O)
  (hs : s.entries.Nodup) (ht : t.entries.Nodup) (P : Straight.Add I O)

def reversal := freeze (Record.network s t hs ht P).transpose

theorem size : (reversal s t hs ht P).size = t.size + 2*P.gates.length + s.size := by
  rw [reversal,frozen_size]
  simp only [Transpose.Network.transpose,Record.network,List.length_map,List.length_reverse,
    record_length]

theorem exact : (reversal s t hs ht P).compile = Record.reverse s t hs ht P := by
  rw [Listing.compiled,reversal,frozen]
  rfl

end
variable [DecidableEq D] (α : Schedule D) (nd : α.entries.Nodup)
  (hd : 0 < d) (B : ℕ) (large : 16^8 ≤ α.size) (many : d ≤ B)

def keys : Schedule (Fin B × Key d D) := wordsSchedule (options α) d B

omit [DecidableEq D] in
theorem words (m : ℕ) : (wordsSchedule α d m).size = m*α.size^d := by
  rw [wordsSchedule,Schedule.size_pair,Schedule.size_fin]
  exact congrArg (m*·) (indices_size ..)

def forward (large : 16^8 ≤ α.size) (many : d ≤ B) :=
  (Probe.digit α nd hd B large many).cache (keys (d:=d) α B)

include large many in
theorem forward_ok :
    (forward α nd hd B large many).1 = digitCode α nd hd B ∧
    (forward α nd hd B large many).2 ≤
      40000*B*α.size^d*(2000000000*B*α.size^d + B*(α.size^d)^2) := by
  obtain ⟨eq,le⟩ := (Probe.digit α nd hd B large many).cache_ok (keys (d:=d) α B)
  have a : (options α).size = α.size+1 := by simp [options,Schedule.size]
  have b : α.size+1 ≤ α.size^2 := by nlinarith
  have sz : (keys (d:=d) α B).size ≤ B*(α.size^d)^2 := by
    rw [keys,words,a,←pow_mul,Nat.mul_comm d 2,pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b d)
  have w := (digitCode_spec α nd hd B large many).1
  refine ⟨eq,le.trans ?_⟩
  exact (Nat.add_le_add (Nat.mul_le_mul_left _ w) (Nat.mul_le_mul_left _ sz)).trans_eq (by ring)

def flipped (large : 16^8 ≤ α.size) (many : d ≤ B) :=
  let l := marks α d B
  let x := (forward α nd hd B large many).1
  reversal (wordsSchedule α d B) (Schedule.fin l.length) (words_nd α B d nd)
    (List.nodup_finRange _) (x.select l.get)

include large many in
theorem flip_ok :
    ((flipped α nd hd B large many).compile.route (marks α d B).get id =
      dualCode α nd hd B) ∧
    (flipped α nd hd B large many).visits ≤ 8*(2000000002*B*α.size^d+1)^2 := by
  unfold flipped
  simp only [(forward_ok α nd hd B large many).1]
  refine ⟨by erw [exact];rfl,?_⟩
  apply Listing.visits_bound _ |>.trans
  erw [size,words,Schedule.size_fin,select_size]
  have b := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (n:=d) (by decide : 0<8))) (extra_bound α large d)
  have m : (marks α d B).length ≤ B*α.size^d := by
    simp only [marks,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat,List.length_finRange]
    exact Nat.mul_le_mul_left B b
  have w := (digitCode_spec α nd hd B large many).1
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [mul_assoc 2000000002]
  rw [mul_assoc 1000000000] at w
  omega

end ThinMatmul.WordRAM.Flat.Bank
