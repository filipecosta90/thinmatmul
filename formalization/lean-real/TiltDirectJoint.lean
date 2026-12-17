import TiltDirectExtra

/-! A single pass extracts multipliers in the stored order. Back substitution
stores just the suffix of coefficients already seen. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace ThinMatmul.BudgetTransfer.Flat
open IntegralPlain SmoothOrders
variable {n : ℕ}
namespace Joint

def backward : List ℕ → ℕ × List ℤ × ℕ
  | [] => (0,[],0)
  | x::xs =>
    let r := backward xs
    let z := Select.solve x r.1
    (z.g, z.a :: r.2.1.map (z.b * ·), z.calls + r.2.2)

variable {A : Type} [DecidableEq A] (f : A → ℕ)

theorem absent {x : A} {xs : List A} (h : x ∉ xs) : (Select.joint f xs).2 x = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.mem_cons, not_or] at h
    simp [Select.joint,h.1,ih h.2]

theorem back (xs : List A) (h : xs.Nodup) :
    backward (xs.map f) =
      ((Select.joint f xs).1,xs.map (Select.joint f xs).2,Select.divisions f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp h
    rw [List.map_cons,backward,ih h,Select.divisions,Select.joint,List.map_cons]
    simp only [ite_true,absent f hx,mul_zero,add_zero,List.map_map,Prod.mk.injEq,
      true_and,and_true,List.cons.injEq]
    apply List.map_congr_left
    intro y hy
    have e : y ≠ x := fun h => hx (h ▸ hy)
    simp [e]

def shrink (xs : List ℕ) (cs : List ℤ) :=
  let a : ℤ := xs.headD 1
  let k := (xs.zipWith (fun (x : ℕ) (c : ℤ) => (x:ℤ)*(c/a)) cs).sum
  match cs with
  | [] => []
  | c::rest => (c%a+k) :: rest.map (· % a)

omit [DecidableEq A] in
theorem zip (l : List A) (g : A → ℤ) (op : ℕ → ℤ → ℤ) :
    (l.map f).zipWith op (l.map g) = l.map (fun i => op (f i) (g i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

theorem begin_two (n : ℕ) : ∃ l, indices n = Select.binary n :: l := by
  have incl := (primes n).covers (Select.binary n)
  change _ ∈ indices n at incl
  have sorted : (indices n).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  cases eq : indices n with
  | nil => simp [eq] at incl
  | cons i l =>
    rw [eq] at incl sorted
    have upper : i ≤ Select.binary n := by
      rcases List.mem_cons.mp incl with h|h
      · exact h.ge
      exact (List.pairwise_cons.mp sorted).1 _ h
    have lower : Select.binary n ≤ i := (Nat.mem_primesLE.mp i.property).2.two_le
    exact ⟨l,by rw [le_antisymm upper lower]⟩

theorem reduce (u : choices n → ℕ) :
    shrink ((indices n).map u) ((indices n).map (Select.joint u (indices n)).2) =
      (indices n).map (Select.reduced u (Select.binary n) (indices n)) := by
  have nd : (indices n).Nodup := Finset.sort_nodup _ _
  obtain ⟨l,h⟩ := begin_two n
  let c := (Select.joint u (indices n)).2
  let a : ℤ := u (Select.binary n)
  let fn := fun i => (u i:ℤ)*(c i / a)
  have total : ((indices n).map fn).sum = ∑ i, fn i := by
    rw [← List.sum_toFinset fn nd]
    simp [indices]
  have first : ((indices n).map u).headD 1 = u (Select.binary n) := by rw [h];rfl
  unfold shrink
  rw [first]
  dsimp only
  rw [zip]
  change (match (indices n).map c with
    | [] => []
    | d::rest => (d%a + ((indices n).map fn).sum) :: rest.map (· % a)) =
    (indices n).map (fun i => c i%a + if i = Select.binary n then ∑ j, fn j else 0)
  rw [total,h,List.map_cons,List.map_cons]
  rw [h] at nd
  simp only [ite_true,List.cons.injEq,true_and,List.map_map]
  apply List.map_congr_left
  intro y hy
  have ne : y ≠ Select.binary n := fun e => (List.nodup_cons.mp nd).1 (e ▸ hy)
  simp [ne]
end Joint
end ThinMatmul.BudgetTransfer.Flat
