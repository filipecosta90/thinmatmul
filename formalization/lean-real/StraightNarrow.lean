import StraightPanels

/-! Construct the complete narrow panel as a signed straight-line program.
All choices of masks, schedules, packet graphs and repairs are deterministic. -/
namespace ThinMatmul.Straight
open Panel
variable {a b v : Nat}
set_option exponentiation.threshold 262144

structure Narrow (a b v : Nat) where
  P : MM a b v
  eq : DecidableEq P.W
  ok : P.Correct
  products : P.products*v ≤ a*b*(v+15)
  work : P.work ≤ 100000000000*a*b

def narrow (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) : Narrow a b v := by
  by_cases small : v < 4
  · let P := Bilinear.directCode a b v
    obtain ⟨ok,pr,x,y,z⟩ := Bilinear.directCode_spec a b v
    rw [Nat.mul_right_comm a] at pr z
    refine ⟨P,Bilinear.direct_eq a b v,ok,?_,?_⟩
    · rw [pr,Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul (Nat.le_of_lt small) (Nat.le_of_lt small)
      omega
    rw [Bilinear.work,x,y,pr,z]
    have := Nat.mul_le_mul_left (a*b) (Nat.le_of_lt small)
    rw [Nat.mul_assoc 100000000000]
    omega
  have base : 2 ≤ v.log2 := Nat.le_of_not_lt (fun h =>
    small ((Nat.log2_lt (Nat.ne_of_gt hv)).mp h))
  let m := v.log2+1
  let t := 16*m
  let d := 512*t
  let p := 2^32
  let Q := p^t
  let s := p^(d/2)
  have room : v ≤ 2^m := Nat.le_of_lt Nat.lt_log2_self
  obtain ⟨B,r⟩ := readyCode (p := p) (s := s) (Q := Q) (d := d) (t := t)
    rfl hv (Nat.succ_pos _) room rfl rfl rfl rfl
  have fit : Q*s*v ≤ v^262144 := batch_fit (n := v) (p := p) (m := m) (d := d) (t := t)
    rfl base rfl rfl rfl rfl rfl
  have sub : s*v ≤ Q*s*v := by
    rw [Nat.mul_assoc]
    simpa using Nat.mul_le_mul_right (s*v) B.pq
  have left := Nat.le_trans fit ha
  have right := Nat.le_trans sub (Nat.le_trans fit hb)
  obtain ⟨ok,eq,w⟩ := Bilinear.panelsCode_spec a b B r
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) left)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hv) right)
  exact ⟨Bilinear.panelsCode a b B r,Bilinear.panelsCode_eq a b B r,ok,
    by rw [eq]; exact tiled_bound B left right r.budget,w⟩

def panelCode (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) : MM a b v :=
  (narrow ha hb hv).P

instance panelCode_eq (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) :
    DecidableEq (panelCode ha hb hv).W := (narrow ha hb hv).eq

theorem panelCode_spec (ha : v^262144 ≤ a) (hb : v^262144 ≤ b) (hv : 0 < v) :
    let P := panelCode ha hb hv
    P.Correct ∧ P.products*v ≤ a*b*(v+15) ∧ P.work ≤ 100000000000*a*b :=
  ⟨(narrow ha hb hv).ok,(narrow ha hb hv).products,(narrow ha hb hv).work⟩

end ThinMatmul.Straight
