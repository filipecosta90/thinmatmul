import BorderPairBudget
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
noncomputable section
namespace ThinMatmul.Border.Global
open Dyad Tail
variable {n a b s r : ℕ} {l : List Dyadic.Pair} {jobs : Jobs} {v : Box}


theorem Matches.multiplier {t : Track s} {code : List Tail.Move}
    (h : Matches t r code) (i : Fin 3) (w : List Bool) (hw : w.length < s)
    (active : (t.run i).target w.length ≠ (t.run i).output w)
    (read : (t.run i).leg w ≠ 0) :
    let m := code[w.length]'(hw.trans_eq h.length)
    (t.p w.length + if m.aim = none then 0 else 2) * (t.run i).span (w++[true]) =
      t.p w.length * (t.run i).span w := by
  intro m
  have hc := h.step _ (hw.trans_eq h.length)
  have eq : t.y w.length = aim m.aim := hc.target
  have keep (z) (ne : z ≠ t.y w.length) : t.v w.length z = t.v (w.length+1) z := by
    simpa [bump,ne] using congrFun (t.drop _ hw) z
  have sum : t.v w.length 0+(if m.aim = none then 0 else t.h w.length)+1 =
      t.v w.length 1 + t.v w.length 2 := hc.sum
  unfold Series.span
  rw [Series.next _ _ hw,List.length_append]
  change (t.p w.length + _) * extent (t.v (w.length+1)) (t.y w.length) =
    _ * extent (t.v w.length) (t.out i w)
  change t.y w.length ≠ t.out i w at active
  by_cases h0 : m.aim = none
  · simp only [h0,aim] at eq
    have o : t.out i w ≠ 0 := by omega
    rw [ite_eq_left h0,Nat.add_zero]
    simp only [ite_eq_left h0,Nat.add_zero] at sum
    have a := keep 1 (by omega)
    have b := keep 2 (by omega)
    rw [extent,extent,ite_eq_left eq,ite_eq_right o]
    congr 1
    omega
  · have j : t.y w.length ≠ 0 := by
      rw [eq]
      cases g : m.aim with
      | none => contradiction
      | some b => cases b <;> decide
    have o : t.out i w = 0 := by
      by_contra ne
      apply read
      simp [Series.leg,remaining,Track.run,j,ne]
    have a := keep 0 j.symm
    rw [ite_eq_right h0,extent,extent,ite_eq_right j,ite_eq_left o,←a,Nat.add_mul]
    rw [ite_eq_right h0] at sum
    have div := t.div w.length hw
    rw [Nat.succ_mul] at div
    rw [show t.v w.length 1 + t.v w.length 2 - 1 =
        t.v w.length 0 + t.h w.length by omega,Nat.mul_add]
    omega

theorem Matches.prescribed {t : Track s} {code : List Tail.Move}
    (h : Matches t r code) (i : Fin 3) : (t.run i).Prescribed := by
  intro w hw ne read
  let m := code[w.length]'(hw.trans_eq h.length)
  have hc := h.step _ (hw.trans_eq h.length)
  have hp : 0 < t.p w.length := lt_of_lt_of_le (by decide) (t.width _ hw)
  have hv := (t.run i).span_pos _ hw.le
  have e := h.multiplier i w hw ne read
  let z : ℕ := if m.aim = none then 0 else 2
  have eq : ((t.p w.length : ℝ) + z) * ((t.run i).span (w++[true]):ℝ) =
      (t.p w.length:ℝ) * (t.run i).span w := by
    exact_mod_cast (show (t.p w.length+z)*_ = _ from e)
  have hz : t.prob w.length * ((t.p w.length:ℝ)+z) = 1 := by
    simpa only [hc.prob,z,m,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat] using hc.inv
  have part := (t.run i).partition_x w hw ne read
  have pr : ((t.p w.length:ℝ)+1) * (t.run i).span (w++[false]) + (t.run i).span (w++[true]) =
      (t.p w.length:ℝ) * (t.run i).span w := by
    exact_mod_cast part
  have hq : t.prob w.length * ((t.p w.length:ℝ) * (t.run i).span w) =
      (t.run i).span (w++[true]) := by rw [←eq,←mul_assoc,hz,one_mul]
  change 1-t.prob w.length = ((t.p w.length:ℝ)+1) * (t.run i).span (w++[false]) /
    ((t.p w.length:ℝ) * (t.run i).span w)
  rw [eq_div_iff (by positivity),sub_mul,one_mul,hq]
  linarith

end ThinMatmul.Border.Global
