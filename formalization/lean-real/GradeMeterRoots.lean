import GradeMeterCost

/-! Join all physical root tasks in chronological order. In particular
the number of copies affects the output length, but does not multiply
the charge for an individual grade query. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
namespace ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
open Layer ChainRows Cascade.Compile
open Population (ell r)
variable {P h n m d t H p b c N : ℕ} {hm : 0 < m} {I J : Type}
    {gs : SingleRun.Lists} {W : SmoothOrders.needed n gs → ℕ}
    (R : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)

def blockBits (n : ℕ) := n^31 * (n^5 * n^5) + (n+1)*(2*n^5)

theorem bits_slots (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5) :
    (countSlots n d).log2 ≤ blockBits n := by
  have hh := (Nat.lt_two_pow_self (n:=radius n+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (capacity hn))
  have e : r n*ell n ≤ n^5 := by
    rw [Nat.mul_assoc] at hd
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < n)).trans (hd.trans hu)
  have y : SmoothOrders.reservation n (2^n) ≤ 2^(n+1) := by
    rw [SmoothOrders.reservation,pow_succ 2 n]
    have := Nat.div_le_self (2^n) (n^20)
    omega
  have hi : countSlots n d ≤ 2^blockBits n := by
    rw [countSlots,blockBits,pow_add,pow_mul 2 (n^31),pow_mul 2 (n+1)]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left hh _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul hu e)))
      ((Nat.pow_le_pow_left y _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul_left 2 hu)))
  by_cases ht : countSlots n d = 0
  · rw [ht];exact Nat.zero_le _
  exact Nat.le_of_lt_succ ((Nat.log2_lt ht).mpr
    (hi.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

def rootFee (n : ℕ) := 10*n*price n (blockBits n)

theorem root_poly {f : ℕ → ℕ} (x : Poly f) : Poly (fun i => rootFee (f i)) := by
  have u := x.power 5
  have y := ((x.power 31).mul (u.mul u)).add
    ((x.add (Poly.constant 1)).mul ((Poly.constant 2).mul u))
  exact ((Poly.constant 10).mul x).mul (price_poly x y)

def group (h i : ℕ) : List Form → Bill (List Fraction)
  | [] => ⟨[],0⟩
  | f::fs =>
    let x := compute f h i
    let y := group h i fs
    ⟨x.out ++ y.out, x.fee + y.fee⟩

def descriptors (n d : ℕ) (W : SmoothOrders.needed n gs → ℕ)
    (q : SmoothOrders.Reserved n H (SmoothOrders.lengthAt n gs) p m W)
    (xs : List (List (Fin (2*d)))) := xs.map (fun a => formTask q d a.length)

theorem group_ok (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (k : Place n d) (xs : List (List (Fin (2*d))))
    (sub : ∀ a ∈ xs, a ∈ pieces n d) :
    let y := group (radius n) k.val (descriptors n d W R xs)
    y.out.map Fraction.read = grades (joinTasks R xs) k ∧
    y.fee ≤ xs.length * price n (countSlots n d).log2 := by
  induction xs with
  | nil => exact ⟨rfl, Nat.zero_le _⟩
  | cons a xs ih =>
    have live := sub a List.mem_cons_self
    have nd := Initial.disjoint hn hd live
    have fit := Initial.short hn hd _ live
    have e := task_cost R hn hu fit (RootSlices.short nd) (orderSlice nd) k
    have y := ih (fun i hi => sub i (List.mem_cons_of_mem _ hi))
    change (compute _ _ _).out.map Fraction.read = _ ∧ _ at e
    change (group _ _ _).out.map Fraction.read = _ ∧ _ at y
    have grow : joinTasks R (a::xs) = (joinTasks R xs).seq
        (task R fit (RootSlices.short nd) (orderSlice nd)) := by
      simp only [joinTasks,List.foldr_cons,Replay.slice,dite_eq_left (And.intro nd fit)]
    simp only [descriptors,List.map_cons,group,List.map_append,grow,seq,List.length_cons] at y ⊢
    exact ⟨by rw [e.1,y.1], (Nat.add_le_add e.2 y.2).trans_eq
      (by rw [Nat.add_comm (price ..),Nat.succ_mul xs.length])⟩

def initial (k : ℕ) (d : ℕ) := group (radius n) k (descriptors n d W R (pieces n d))

theorem initial_ok (L : ℕ) (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (z : MatrixSlot L n d) :
    ((initial R z.2.val d).out.map Fraction.read = grades (Replay.all L n d R) z) ∧
      (initial R z.2.val d).fee ≤ rootFee n := by
  have e := group_ok R hn hd hu z.2 (pieces n d) (fun _ t => t)
  have few : (pieces n d).length ≤ 10*n :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Population.ell_pos _))).trans (Initial.count hn hd)
  rw [Replay.all,dup]
  refine ⟨e.1,e.2.trans (Nat.mul_le_mul few ?_)⟩
  have v := bits_slots hn hd hu
  dsimp only [price,pay,atom]
  gcongr


/-- Sum of all grade-generation fees in the initial physical table,
including passive duplicates, charging a separate query for each row. -/
theorem table (L : ℕ) (hn : 513 ≤ n) (hd : n*r n*ell n ≤ d) (hu : d ≤ n^5)
    (s : Schedule (MatrixSlot L n d)) :
    s.total (fun z => (initial R z.2.val d).fee) ≤ s.size * rootFee n :=
  Schedule.total_le _ _ (fun z => (initial_ok R L hn hd hu z).2)

theorem issue_table (l : List (ColumnX.Axis hm)) (hn : 513 ≤ n)
    (hu : d ≤ n^5) (q : ColumnX.Good n l) (fit : l.length ≤ d*ell n^2)
    (enough : b * ColumnX.padded n d * ColumnX.volume l ≤ N) :
    (Schedule.fin N).total (fun k =>
      (compute (formIssue l n d b) (radius n) k.val).fee) ≤ N * price n N.log2 := by
  have e := Schedule.total_le (Schedule.fin N) (fun k =>
    (compute (formIssue l n d b) (radius n) k.val).fee)
    (fun k => (charged (fit_issue l hn hu q fit enough) k.isLt).trans (ceiling ..))
  rw [Schedule.size_fin] at e
  exact e

end ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter
