import ThinMatmul.PackedRamEncoding

/-!
# Multiplication by tables of bit fragments

Each address specifies a pair of positions and two width-w bit
strings. The answer is the entire tuple of products. No alignment
between cuts, lane boundaries or residue boundaries is assumed.
-/
namespace ThinMatmul.PackedRam
open Lean.Grind AddCommMonoid Universal
universe u v z
variable {U : Type u} {V : Type v} {W : Type z}
  [IntModule U] [IntModule V] [IntModule W] {s t g w : Nat}

/-- Return the contribution of one piece at its original bit positions. -/
def fragment (E : Encoding U s) (i : Nat) (x : Word w) (a : Fin g) : U :=
  sum s fun j =>
    let k := a.val*s+j
    if k/w = i then (if x.val.testBit (k%w) then E.weight j else 0) else 0

def piece (w : Nat) (x : Word s) (i : Nat) := extract x (i*w) w

theorem piece_bit (hw : 0 < w) (x : Word s) (k : Nat) :
    (piece w x (k/w)).val.testBit (k%w) = x.val.testBit k := by
  rw [piece,extract_bit _ _ (Nat.mod_lt _ hw),Nat.mul_comm (k/w),Nat.div_add_mod]

theorem fragments (E : Encoding U s) (hw : 0 < w) (x : Fin g → U) (a : Fin g) :
    sum (blocks (g*s) w) (fun i => fragment E i (piece w (E.tuple x) i) a) = x a := by
  unfold fragment
  rw [sum_swap]
  refine Eq.trans ?_ (E.read (x a))
  apply sum_congr
  intro j hj
  let k := a.val*s+j
  have hk : k < g*s := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ a.isLt)
  let z := if (E.encode (x a)).val.testBit j then E.weight j else 0
  refine Eq.trans (b:=sum (blocks (g*s) w) (fun i => if k/w = i then z else 0)) ?_ ?_
  · apply sum_congr
    intro i hi
    by_cases h : k/w = i
    · subst i
      simp only [k,ite_true,piece_bit hw,E.tuple_bit _ _ hj,z]
    · simp only [k] at h
      simp [h,k]
  · rw [sum_single,ite_eq_left (block_lt hk hw)]

variable (μ : Biadditive U V W)

theorem zero_left (b : V) : μ.apply 0 b = 0 := by
  have := μ.left 0 0 b
  rw [add_zero] at this
  grind

theorem zero_right (a : U) : μ.apply a 0 = 0 := by
  have := μ.right a 0 0
  rw [add_zero] at this
  grind

theorem sum_left (n : Nat) (x : Nat → U) (b : V) :
    sum n (fun i => μ.apply (x i) b) = μ.apply (sum n x) b := by
  induction n with
  | zero => exact (zero_left μ _).symm
  | succ n ih => rw [sum,sum,μ.left,ih]

theorem sum_right (n : Nat) (a : U) (y : Nat → V) :
    sum n (fun i => μ.apply a (y i)) = μ.apply a (sum n y) := by
  induction n with
  | zero => exact (zero_right μ _).symm
  | succ n ih => rw [sum,sum,μ.right,ih]

abbrev Positions (g s t w : Nat) := Fin (blocks (g*s) w) × Fin (blocks (g*t) w)
abbrev Address (g s t w : Nat) := Positions g s t w × Word w × Word w

def positions (g s t w : Nat) : Schedule (Positions g s t w) :=
  (Schedule.fin _).pair (Schedule.fin _)

def addresses (g s t w : Nat) : Schedule (Address g s t w) :=
  (positions g s t w).pair ((Schedule.fin _).pair (Schedule.fin _))

theorem lookups (g s t w : Nat) :
    (positions g s t w).size = blocks (g*s) w * blocks (g*t) w := by simp [positions]

theorem entries (g s t w : Nat) :
    (addresses g s t w).size = (positions g s t w).size * 2^(2*w) := by
  simp [addresses,show 2*w = w+w by omega,Nat.pow_add]

variable (E : Encoding U s) (F : Encoding V t)

def answer (a : Address g s t w) (k : Fin g) : W :=
  μ.apply (fragment E a.1.1.val a.2.1 k) (fragment F a.1.2.val a.2.2 k)

def table (g w : Nat) : List (Address g s t w × (Fin g → W)) :=
  (addresses g s t w).entries.map (fun a => (a,answer μ E F a))

theorem table_length (g w : Nat) :
    (table μ E F g w).length = blocks (g*s) w * blocks (g*t) w * 2^(2*w) := by
  rw [table,List.length_map,← Schedule.size,entries,lookups]

def lookup {A : Type} [DecidableEq A] (a : A) : List (A × (Fin g → W)) → (Fin g → W)
  | [] => fun _ => 0
  | (b,z)::l => if a = b then z else lookup a l

theorem at_address (a : Address g s t w) :
    lookup a (table μ E F g w) = answer μ E F a := by
  suffices h : ∀ l : List (Address g s t w), a ∈ l →
      lookup a (l.map (fun b => (b,answer μ E F b))) = answer μ E F a from
    h _ ((addresses g s t w).covers a)
  intro l ha
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [List.map_cons,lookup]
    split
    · subst b; rfl
    · apply ih; simp_all

/-- The list represents the contents of a random-access table.
The only data used to query it are positions and extracted bits. -/
def query (w : Nat) (x : Word (g*s)) (y : Word (g*t)) (i j : Nat) (k : Fin g) : W :=
  if hi : i < blocks (g*s) w then
    if hj : j < blocks (g*t) w then
      lookup ((⟨i,hi⟩,⟨j,hj⟩),piece w x i,piece w y j) (table μ E F g w) k
    else 0
  else 0

def product (w : Nat) (x : Fin g → U) (y : Fin g → V) (k : Fin g) : W :=
  sum (blocks (g*s) w) fun i =>
    sum (blocks (g*t) w) fun j => query μ E F w (E.tuple x) (F.tuple y) i j k

theorem product_correct (hw : 0 < w) (x : Fin g → U) (y : Fin g → V) (k : Fin g) :
    product μ E F w x y k = μ.apply (x k) (y k) := by
  let u := fun i => fragment E i (piece w (E.tuple x) i) k
  let v := fun j => fragment F j (piece w (F.tuple y) j) k
  refine Eq.trans (b:=sum (blocks (g*s) w) (fun i =>
    sum (blocks (g*t) w) (fun j => μ.apply (u i) (v j)))) ?_ ?_
  · apply sum_congr
    intro i hi
    apply sum_congr
    intro j hj
    rw [query,dite_eq_left hi,dite_eq_left hj,at_address]
    rfl
  · simp only [sum_right,sum_left,u,v,fragments E hw,fragments F hw]

end ThinMatmul.PackedRam
