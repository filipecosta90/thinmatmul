import GradeMeterCompute
import TraceBudget

/-! A per-row polynomial in the scale and address bit width. The cost
of traversing a whole table is linear in its row count times this
polynomial. The coefficient values are never evaluated. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4800
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open SpareCopies Layer ChainRows Cascade.Compile
open Population (ell)
variable {P h n m d t H p b c N : ℕ} {hm : 0 < m} {I J : Type}
    {gs : SingleRun.Lists} {W : SmoothOrders.needed n gs → ℕ}
    (R : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)

theorem capacity (hn : 513 ≤ n) : radius n+1 ≤ n^31 := by
  have e : n^24 + 1 ≤ n^25 := Nat.succ_le_of_lt
    (Nat.pow_lt_pow_right (by omega) (show 24 < 25 by decide))
  exact (Nat.succ_le_succ (radius_bound hn).2).trans
    (e.trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem fit_task (hn : 513 ≤ n) (hu : d ≤ n^5)
    (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d) :
    Fits (formTask R d t) (radius n) (n^31) (countSlots n d) := by
  refine ⟨?_,capacity hn,?_,?_⟩
  · unfold formTask
    rw [length_eq]
    exact frame_size R fit ht
  · change (dims (rows R t)).length ≤ _
    rw [dims,List.length_map,rows_size]
    have a : ell n^2 ≤ n := by have := BlockVariance.logarithm hn;omega
    exact ((Nat.mul_le_mul_left _ (size_roots R)).trans fit).trans
      (((Nat.mul_le_mul hu a).trans_eq (pow_succ n 5).symm).trans
        (Nat.pow_le_pow_right (by omega) (by decide)))
  · change ∀ x ∈ dims (rows R t), x ≤ n^31
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ((size R t).size a ha).trans (width_bound hn)

theorem fit_issue (l : List (ColumnX.Axis hm)) (hn : 513 ≤ n) (hu : d ≤ n^5)
    (q : ColumnX.Good n l) (fit : l.length ≤ d*ell n^2)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) :
    Fits (formIssue l n d b) (radius n) (n^31) N := by
  refine ⟨?_,capacity hn,?_,?_⟩
  · unfold formIssue
    rw [length_eq]
    exact (ColumnX.slots_size l hn fit b).trans enough
  · change (dims l).length ≤ _
    rw [dims,List.length_map]
    exact (ColumnX.few l hn hu fit).trans (Nat.pow_le_pow_right (by omega) (by decide))
  · change ∀ x ∈ dims l, x ≤ n^31
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ((ColumnX.support l q).size a ha).trans (width_bound hn)

def atom (A w : ℕ) := (w+w+(A+A+A*A+1)+(A+A+A*A+1)+8)^2

def pay (A w : ℕ) :=
  let a := atom A w
  let head := (1+16*A) * a
  let one := head + head + 24*a
  head + (one + one + (one + one)) + 64*a

def price (n bits : ℕ) := pay (n^31) bits

theorem ceiling (A N : ℕ) : cap A N ≤ pay A N.log2 := by
  have a := Nat.log2_le_self (2*A+1)
  have b := Nat.log2_le_self (A+A+A*A)
  have c := Nat.log2_le_self A
  have u : word N A ≤ atom A N.log2 := Nat.pow_le_pow_left (by omega) 2
  have v : word N N ≤ atom A N.log2 := Nat.pow_le_pow_left (by omega) 2
  have s : word (2*A+1) (2*A+1) ≤ atom A N.log2 := Nat.pow_le_pow_left (by omega) 2
  have t : word (A+A+A*A) (A+A+A*A) ≤ atom A N.log2 := Nat.pow_le_pow_left (by omega) 2
  have x := Nat.mul_le_mul_left (1+16*A) s
  have y := Nat.mul_le_mul_left (1+16*A) u
  unfold cap pay oneDigit
  dsimp only
  omega

theorem price_poly {f g : ℕ → ℕ} (x : Poly f) (y : Poly g) :
    Poly (fun j => price (f j) (g j)) := by
  have z := x.power 31
  have d := ((z.add z).add (z.mul z)).add (Poly.constant 1)
  have a := ((((y.add y).add d).add d).add (Poly.constant 8)).power 2
  have h := ((Poly.constant 1).add ((Poly.constant 16).mul z)).mul a
  have u := (h.add h).add ((Poly.constant 24).mul a)
  exact (h.add ((u.add u).add (u.add u))).add ((Poly.constant 64).mul a)

theorem task_cost (hn : 513 ≤ n) (hu : d ≤ n^5)
    (fit : t*(n+1) ≤ d*ell n^2) (ht : t ≤ 2*d)
    (e : Address n d (2*d) ≃ Slice n d t) (k : Place n d) :
    let r := compute (formTask R d t) (radius n) k.val
    r.out.map Fraction.read = grades (task R fit ht e) k ∧ r.fee ≤ price n (countSlots n d).log2 := by
  exact ⟨(congrArg (List.map Fraction.read) (compute_eq ..)).trans (task_eq R fit ht e k).symm,
    (charged (fit_task R hn hu fit ht) k.isLt).trans (ceiling ..)⟩

theorem issue_cost (l : List (ColumnX.Axis hm)) (a : Decisions l) (hn : 513 ≤ n)
    (hu : d ≤ n^5) (q : ColumnX.Good n l) (fit : l.length ≤ d*ell n^2)
    (e : I ≃ Fin b) (src dst : ColumnX.Address l I n d ↪ Fin N)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) (k : Fin N) :
    let r := compute (formIssue l n d b) (radius n) k.val
    r.out.map Fraction.read = grades (ColumnX.issue l a hn q fit e src dst enough) k ∧
      r.fee ≤ price n N.log2 := by
  exact ⟨(congrArg (List.map Fraction.read) (compute_eq ..)).trans
      (issue_eq l a hn q fit e src dst enough k).symm,
    (charged (fit_issue l hn hu q fit enough) k.isLt).trans (ceiling ..)⟩

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
