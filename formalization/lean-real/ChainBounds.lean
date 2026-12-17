import ChainEdgeControl
import ChainResetGrades
import ChainBlockBill

/-! The fixed fan and edge allowances of the actual array suffice for
the polynomial window sizes. The exponent of the spare digit matters
here, since the shear uses powers up to that digit's radix. -/
namespace ThinMatmul.ChainRows.Prefix.Machine
open IntegralAlgebra WindowPower
open Initial (radius)
open SmoothOrders (commonBits)
open Population (ell ell_pos)
open ReaderPolicy (WindowData)
noncomputable section
variable {n d r m A t : ℕ} {T : Type} {g : T → ℝ}

theorem digit_space (hn : 513 ≤ n) : max (radius n+1) 2 ≤ n^14 := by
  have log : 2^ell n ≤ n*2 := by
    rw [ell,pow_succ]
    exact Nat.mul_le_mul_right _ ((Nat.log2_self_le (by omega : n-1 ≠ 0)).trans (Nat.sub_le _ _))
  have h : radius n ≤ n^12*4096 := by
    rw [radius,Nat.mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left log 12).trans_eq (mul_pow ..)
  have y := Nat.mul_le_mul_left (n^12) (show 4097 ≤ n^2 by nlinarith)
  rw [← pow_add] at y
  simp only [Nat.reduceAdd] at y
  have p : 0 < n^12 := Nat.pow_pos (by omega)
  omega

theorem bit_bill (hn : 513 ≤ n) (ht : t ≤ n^7) :
    Edge.bill (radius n) t (n^6) (commonBits n) (n^2) ≤ n^29 := by
  have pos : 0 < n := by omega
  have a := (Initial.common_bits hn).trans (Nat.pow_le_pow_right pos (by decide : 4 ≤ 6))
  have b := Nat.pow_le_pow_right pos (by decide : 2 ≤ 6)
  have c := Nat.mul_le_mul_left (n^6) (show 4 ≤ n by omega)
  rw [← pow_succ] at c
  simp only [Nat.reduceAdd] at c
  have e : n^6+2*commonBits n+n^2 ≤ n^7 := by omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul (digit_space hn) ht) e).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right pos (by decide)

theorem bit_limit (hm : 0 < m) (hn : 513 ≤ n) (order : m ≤ 2^commonBits n)
    (ws : WindowData.Windows (E m) n r g)
    (small : ∀ W ∈ ws, ∀ x, Edge.Selected (n^6) (W.setup x).control)
    (short : ∀ W ∈ ws, W.reset.moves ≤ n^7) :
    ∀ f ∈ (tape (radius n) (by omega : 2 ≤ n) ws).steps, EdgeBits m (n^29) f := by
  apply Edge.split_bits hm _ order (u:=n^2) _ _ _ small (fun W hw => bit_bill hn (short W hw))
  rw [← pow_add]
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ?_
  rw [← pow_mul,sq]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

theorem root_limit (hn : 513 ≤ n) (hd : d ≤ n^5) (hr : r ≤ 4*d) : r ≤ n^6 := by
  rw [pow_succ']
  exact hr.trans (Nat.mul_le_mul (by omega) hd)

theorem length_limit (hn : 513 ≤ n) (hd : d ≤ n^5) (hr : r ≤ 4*d)
    (ws : WindowData.Windows (E m) n r g)
    (short : ∀ W ∈ ws, W.reset.moves ≤ n^7) (few : ws.length ≤ 2*ell n)
    (ha : 38 ≤ A) :
    (6*r+2)*ws.length + moves ws + 2 ≤ n^A ∧ 4*ell n + 16*ws.length + 2 ≤ A*ell n := by
  have log := (SingleRun.ell_le_r n).trans (Population.mesh_size (by omega : 257 ≤ n)).2.1
  have pos : 0 < n := by omega
  have wn : ws.length ≤ n^2 := by rw [sq]; nlinarith
  have mv : moves ws ≤ ws.length*n^7 := by
    have aux (l : WindowData.Windows (E m) n r g)
        (h : ∀ W ∈ l, W.reset.moves ≤ n^7) : moves l ≤ l.length*n^7 := by
      induction l with
      | nil => simp [moves]
      | cons W l ih =>
        change W.reset.moves + moves l ≤ (l.length+1)*n^7
        rw [Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add (ih (fun w hw => h w (List.mem_cons_of_mem _ hw))) (h W List.mem_cons_self)
    exact aux ws short
  have r0 := root_limit hn hd hr
  have enough := Nat.mul_le_mul_left (n^6) (show 8 ≤ n by omega)
  rw [← pow_succ] at enough
  simp only [Nat.reduceAdd] at enough
  have p : 0 < n^6 := Nat.pow_pos pos
  have k := Nat.mul_le_mul (show 6*r+2 ≤ n^7 by omega) wn
  have j := mv.trans (Nat.mul_le_mul_right _ wn)
  rw [← pow_add] at k j
  simp only [Nat.reduceAdd] at k j
  have pl : 0 < n^9 := Nat.pow_pos pos
  have l := Nat.mul_le_mul_left (n^9) (show 4 ≤ n by omega)
  rw [← pow_succ] at l
  simp only [Nat.reduceAdd] at l
  have e := Nat.pow_le_pow_right pos (show 10 ≤ A by omega)
  have := Nat.mul_le_mul_right (ell n) ha
  have := ell_pos n
  constructor <;> omega

end
end ThinMatmul.ChainRows.Prefix.Machine
