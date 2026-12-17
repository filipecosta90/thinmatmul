import ThinMatmul.PackedRamProgram

/-!
# Exact signed integer products from one modulus

The prime or modulus is an input. Every call uses the same modulus
and the same matrix dimensions. Only the returned digit products
need a bound on their magnitudes.
-/
namespace ThinMatmul.PackedRam.Integer
open Lean.Grind
universe u
variable {D r s m M P p : Nat} {I : Type} {x y : Int}

def digit (D : Nat) (x : Int) (i : Nat) : Int :=
  x.sign * ((x.natAbs / D^i % D : Nat):Int)

def rebuild (D r : Nat) (x : Nat → Int) :=
  sum r fun i => (D:Int)^i * x i

theorem digit_bound (hd : 0 < D) (x : Int) (i : Nat) : (digit D x i).natAbs ≤ D-1 := by
  have h := Nat.mod_lt (x.natAbs/D^i) hd
  rw [digit,Int.natAbs_mul,Int.natAbs_sign]
  change (if x = 0 then 0 else 1) * (x.natAbs / D^i % D) ≤ _
  split <;> first | rw [Nat.one_mul]; omega | rw [Nat.zero_mul]; omega

theorem truncated (D r : Nat) (x : Int) :
    rebuild D r (digit D x) = x.sign * ((x.natAbs % D^r : Nat):Int) := by
  unfold rebuild
  induction r with
  | zero => simp [sum]
  | succ r ih =>
    rw [sum,ih,Nat.mod_pow_succ,Int.natCast_add,Int.natCast_mul,Int.natCast_pow,digit]
    grind

theorem rebuild_exact (h : x.natAbs < D^r) : rebuild D r (digit D x) = x := by
  rw [truncated,Nat.mod_eq_of_lt h,Int.sign_mul_natAbs]

theorem rebuild_add (D r : Nat) (f g : Nat → Int) :
    rebuild D r (fun i => f i + g i) = rebuild D r f + rebuild D r g := by
  simp only [rebuild,Int.mul_add,sum_add]

theorem expand (hx : x.natAbs < D^r) (hy : y.natAbs < D^s) :
    rebuild D r (fun i => rebuild D s (fun j => digit D x i * digit D y j)) = x*y := by
  have right (a : Int) (n : Nat) : rebuild D n (fun j => a * digit D y j) =
      a * rebuild D n (digit D y) := by
    unfold rebuild
    induction n with
    | zero => simp [sum]
    | succ n ih => rw [sum,sum,ih]; grind
  have left (n : Nat) : rebuild D n (fun i => digit D x i * y) =
      rebuild D n (digit D x) * y := by
    unfold rebuild
    induction n with
    | zero => simp [sum]
    | succ n ih => rw [sum,sum,ih]; grind
  simp only [right,rebuild_exact hy,left,rebuild_exact hx]

def center (p : Nat) (x : Int) := if (p:Int) ≤ 2*x then x-p else x

theorem recover (small : 2*x.natAbs < p) : center p (x % p) = x := by
  have h := Int.natAbs_eq x
  unfold center
  by_cases h₁ : 0 ≤ x
  · rw [Int.emod_eq_of_lt h₁ (by omega),ite_eq_right (by omega)]
  · rw [← Int.add_emod_right x p,Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

theorem dot_bound (hd : 0 < D) (A B : I → Int) (i j : Nat) (l : List I) :
    (l.map (fun k => digit D (A k) i * digit D (B k) j)).sum.natAbs ≤
      l.length * (D-1)^2 := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length,Nat.add_comm _ ((D-1)^2)]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    apply Nat.add_le_add _ ih
    rw [Int.natAbs_mul,Nat.pow_two]
    exact Nat.mul_le_mul (digit_bound hd _ _) (digit_bound hd _ _)

theorem expand_dot (l : List I) (A B : I → Int) (ha : ∀ k, (A k).natAbs < D^r)
    (hb : ∀ k, (B k).natAbs < D^s) :
    rebuild D r (fun i => rebuild D s (fun j =>
      (l.map (fun k => digit D (A k) i * digit D (B k) j)).sum)) =
    (l.map (fun k => A k * B k)).sum := by
  induction l with
  | nil => simp [rebuild,sum_zero]
  | cons k l ih =>
    simp only [List.map_cons,List.sum_cons,rebuild_add,expand (ha k) (hb k),ih]

theorem prime_room (size : m ≤ D^4) (large : 2*D^6 < p) : 2*(m*(D-1)^2) < p := by
  have h := Nat.mul_le_mul size (Nat.pow_le_pow_left (Nat.sub_le D 1) 2)
  rw [← Nat.pow_add] at h
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h) large

def split (D : Nat) (X : I → Int) (i : Nat) := fun k => digit D (X k) i

def result (D r s p : Nat) (run : (Cell M m → Int) → (Cell m P → Int) → Cell M P → Int)
    (X : Cell M m → Int) (Y : Cell m P → Int) (o : Cell M P) :=
  rebuild D r fun i => rebuild D s fun j =>
    center p (run (split D X i) (split D Y j) o % p)

theorem exact_product (hd : 0 < D) (size : m ≤ D^4) (large : 2*D^6 < p)
    (run : (Cell M m → Int) → (Cell m P → Int) → Cell M P → Int)
    (correct : ∀ X Y o, run X Y o % p = matrix (times Int) X Y o % p)
    (X : Cell M m → Int) (Y : Cell m P → Int)
    (hx : ∀ i, (X i).natAbs < D^r) (hy : ∀ j, (Y j).natAbs < D^s) (o : Cell M P) :
    result D r s p run X Y o = matrix (times Int) X Y o := by
  let A := fun k => X (o.1,k)
  let B := fun k => Y (k,o.2)
  have h (i j : Nat) :
      center p (run (split D X i) (split D Y j) o % p) =
      ((List.finRange m).map (fun k => digit D (A k) i * digit D (B k) j)).sum := by
    rw [correct]
    apply recover
    have z := dot_bound hd A B i j (List.finRange m)
    rw [List.length_finRange] at z
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ z) (prime_room size large)
  simp only [result,h]
  exact expand_dot _ A B (fun _ => hx _) (fun _ => hy _)

variable {K : Type u} [Ring K]
attribute [local instance] Ring.intCast

def castArray (K : Type u) [Ring K] (X : I → Int) : I → K := fun i => Int.cast (X i)

theorem cast_matrix (X : Cell M m → Int) (Y : Cell m P → Int) (o : Cell M P) :
    matrix (times K) (castArray K X) (castArray K Y) o =
      Int.cast (matrix (times Int) X Y o) := by
  unfold matrix
  induction List.finRange m with
  | nil => exact Ring.intCast_zero.symm
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Ring.intCast_add]
    exact congrArg (fun z => z + _) (Ring.intCast_mul (X (o.1,k)) (Y (k,o.2))).symm

def modular (read : K → Int) (l : Program K (Cell M m ⊕ Cell m P))
    (out : Cell M P → Nat) (X : Cell M m → Int) (Y : Cell m P → Int) (o : Cell M P) :=
  read (scalarOutput l out (castArray K X) (castArray K Y) o)

/-- One ring program, evaluated on each digit pair. The conventional
representative of a cast integer is its least nonnegative residue. -/
theorem from_program (hd : 0 < D) (size : m ≤ D^4) (large : 2*D^6 < p)
    (read : K → Int) (canonical : ∀ x : Int, read (Int.cast x) = x % p)
    (l : Program K (Cell M m ⊕ Cell m P)) (out : Cell M P → Nat)
    (ok : ∀ A B o, scalarOutput l out A B o = matrix (times K) A B o)
    (X : Cell M m → Int) (Y : Cell m P → Int)
    (hx : ∀ i, (X i).natAbs < D^r) (hy : ∀ j, (Y j).natAbs < D^s) (o : Cell M P) :
    result D r s p (modular read l out) X Y o = matrix (times Int) X Y o := by
  apply exact_product hd size large _ _ _ _ hx hy
  intro A B i
  rw [modular,ok,cast_matrix,canonical,Int.emod_emod]

theorem shift_weight (b i j : Nat) :
    (2^b : Nat)^i * (2^b)^j = 2^(b*(i+j)) := by
  rw [← Nat.pow_add,Nat.pow_mul]

/-- The ordinary representative map discharges the residue hypothesis
for Fin p. This includes composite moduli. -/
theorem canonical [NeZero p] (x : Int) :
    ((Int.cast x : Fin p).val:Int) = x % p := by
  have h : 0 < p := Nat.pos_of_ne_zero (NeZero.ne _)
  have a := Int.emod_nonneg x (show (p:Int) ≠ 0 by omega)
  have b := Int.emod_lt_of_pos x (show (0:Int) < p by omega)
  have z : (Int.cast (p:Int) : Fin p) = 0 := by
    rw [Fin.intCast_def,ite_eq_left (by omega)]
    apply Fin.ext
    simp
  have g := congrArg (fun t : Int => (Int.cast t : Fin p)) (Int.emod_add_mul_ediv x p)
  simp only [Ring.intCast_add,Ring.intCast_mul,z,Semiring.zero_mul,Semiring.add_zero] at g
  rw [← g,Fin.intCast_def,ite_eq_left a,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact Int.natAbs_of_nonneg a

theorem modulo [NeZero p] (hd : 0 < D) (size : m ≤ D^4) (large : 2*D^6 < p)
    (l : Program (Fin p) (Cell M m ⊕ Cell m P)) (out : Cell M P → Nat)
    (ok : ∀ A B o, scalarOutput l out A B o = matrix (times (Fin p)) A B o)
    (X : Cell M m → Int) (Y : Cell m P → Int)
    (hx : ∀ i, (X i).natAbs < D^r) (hy : ∀ j, (Y j).natAbs < D^s) (o : Cell M P) :
    result D r s p (modular (fun a => (a.val:Int)) l out) X Y o = matrix (times Int) X Y o :=
  from_program hd size large _ canonical l out ok X Y hx hy o

end ThinMatmul.PackedRam.Integer
