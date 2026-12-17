import RamProbePaid

/-! Bit-list addressing for the archive. The target bound here is
polynomial in the expanded archive size, which already includes every
raw dimension. A unary field is therefore sufficient. Strings are
lists of bits with one end marker. A numeral inside a tuple instead
uses a false terminator. Successor prepends one true bit. -/
namespace ThinMatmul.WordRAM.Flat.Physical

abbrev Bits := List Bool

def num : ℕ → Bits
  | 0 => []
  | n+1 => true :: num n

@[simp] theorem num_size (n : ℕ) : (num n).length = n := by
  induction n <;> simp [num, *]

theorem same_num {i j : ℕ} : num i = num j ↔ i=j :=
  ⟨fun e => by simpa only [num_size] using congrArg List.length e,fun e => congrArg num e⟩

/-- Count bit and list-marker probes. On a mismatch the rest of the
record can still be skipped using its own scan below. -/
def compare : Bits → Bits → Bool × ℕ
  | [],[] => (true,2)
  | [],_::_ => (false,2)
  | _::_,[] => (false,2)
  | x::xs,y::ys =>
    if x=y then let p := compare xs ys; (p.1,p.2+4) else (false,4)

theorem compare_spec (x y : Bits) :
    ((compare x y).1 = true ↔ x=y) ∧ (compare x y).2 ≤ 4*(y.length+1) := by
  induction x generalizing y with
  | nil => cases y <;> simp [compare];omega
  | cons x xs ih =>
    cases y with
    | nil => simp [compare]
    | cons y ys =>
      have h := ih ys
      rw [compare]
      split
      · rename_i e
        exact ⟨by simp only [List.cons.injEq,e,h.1,true_and],by
          dsimp only;rw [List.length_cons];omega⟩
      · rename_i e
        exact ⟨by simp [e],by dsimp only;omega⟩

def parse : Bits → ℕ × Bits
  | [] => (0,[])
  | false::l => (0,l)
  | true::l => let r := parse l; (r.1+1,r.2)

theorem parse_num (i : ℕ) (l : Bits) : parse (num i ++ false::l) = (i,l) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [num,List.cons_append,parse,ih]

/-- The type parameter is a source-language label, encoded in the
archive by a bounded bit string. The charge for writing and parsing
is a bound on bit operations for these particular constructors. -/
structure Port (A : Type) where
  width : ℕ
  price : ℕ
  put : A → Bits
  get : Bits → Option (A × Bits)
  write : A → ℕ
  read : Bits → ℕ
  write_le : ∀ x, write x ≤ price
  read_le : ∀ x rest, read (put x ++ rest) ≤ price
  fit : ∀ x, (put x).length ≤ width
  cancel : ∀ x rest, get (put x ++ rest) = some (x,rest)

namespace Port
variable {A B : Type} (u : Port A) (v : Port B)

theorem get_put (x : A) : u.get (u.put x) = some (x,[]) := by
  simpa only [List.append_nil] using u.cancel x []

theorem inj : Function.Injective u.put := by
  intro i j e
  have q := u.get_put i
  rw [e,u.get_put] at q
  exact (Prod.mk.inj (Option.some.inj q)).1.symm

/-- Allow a full unary range check against n when rebuilding Fin n.
Invalid or truncated records need not be accepted. -/
def fin (n : ℕ) : Port (Fin n) where
  width := n+1
  price := 16*(n+1)
  put i := num i.val ++ [false]
  get l :=
    let x := parse l
    if h : x.1 < n then some (⟨x.1,h⟩,x.2) else none
  write i := 4*(i.val+1)
  read l := 4*((parse l).1+n+1)
  write_le i := by omega
  read_le i l := by simp only [List.append_assoc,List.singleton_append,parse_num];omega
  fit i := by simp only [List.length_append,num_size,List.length_cons,List.length_nil];omega
  cancel i rest := by
    simp only [List.append_assoc,List.singleton_append,parse_num,dite_eq_left i.isLt]

def pair : Port (A × B) where
  width := u.width + v.width
  price := u.price + v.price + 4*(u.width+1)
  put i := u.put i.1 ++ v.put i.2
  get l := do
    let (a,k) ← u.get l
    let (b,r) ← v.get k
    return ((a,b),r)
  write i := u.write i.1 + v.write i.2 + 4*((u.put i.1).length+1)
  read l := u.read l + (match u.get l with | none => 0 | some (_,k) => v.read k) + 4
  write_le i := Nat.add_le_add (Nat.add_le_add (u.write_le _) (v.write_le _))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (u.fit _)))
  read_le i l := by
    simp only [List.append_assoc,u.cancel]
    exact Nat.add_le_add (Nat.add_le_add (u.read_le _ _) (v.read_le _ _)) (by omega)
  fit i := by rw [List.length_append];exact Nat.add_le_add (u.fit _) (v.fit _)
  cancel x l := by simp only [List.append_assoc,u.cancel,v.cancel,Option.bind_some,
    Option.bind_eq_bind,Option.pure_def]

def plus : Port (A ⊕ B) where
  width := u.width + v.width + 1
  price := u.price + v.price + 4
  put
    | .inl a => false :: u.put a
    | .inr b => true :: v.put b
  get
    | [] => none
    | false::l => (u.get l).map fun p => (.inl p.1,p.2)
    | true::l => (v.get l).map fun p => (.inr p.1,p.2)
  write
    | .inl x => u.write x + 4
    | .inr y => v.write y + 4
  read
    | [] => 1
    | false::l => u.read l+4
    | true::l => v.read l+4
  write_le
    | .inl x => Nat.add_le_add_right ((u.write_le x).trans (Nat.le_add_right ..)) _
    | .inr y => Nat.add_le_add_right ((v.write_le y).trans (Nat.le_add_left ..)) _
  read_le
    | .inl x,l => Nat.add_le_add_right ((u.read_le x l).trans (Nat.le_add_right ..)) _
    | .inr y,l => Nat.add_le_add_right ((v.read_le y l).trans (Nat.le_add_left ..)) _
  fit
    | .inl i => Nat.succ_le_succ ((u.fit i).trans (Nat.le_add_right ..))
    | .inr j => Nat.succ_le_succ ((v.fit j).trans (Nat.le_add_left ..))
  cancel i l := by cases i <;> simp [u.cancel,v.cancel]

def grid (a b : ℕ) := (fin a).pair (fin b)
def block (d a b : ℕ) := (fin d).pair (grid a b)
def keys (d a b e : ℕ) := (block d a b).plus (fin e)

end Port
end ThinMatmul.WordRAM.Flat.Physical
