import RamWireArchive

/-! Number only the registers that occur. Searching the raw
occurrences returns the first address as unary bits and counts both
comparisons and their aggregate charge. Boolean equality and its
price are explicit, so an abstract register type is never assumed
to have constant bit complexity. -/
namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {R A B : Type} {n q : ℕ}

structure Test (R : Type) where
  compare : R → R → Bool × ℕ
  correct : ∀ x y, (compare x y).1 = true ↔ x = y

namespace Test

def charged [DecidableEq R] (q : ℕ) : Test R where
  compare x y := (decide (x=y),q)
  correct _ _ := decide_eq_true_iff

/-- On actual bit fields charge probing the current source, rewinding
it, and traversing and rewinding the entire candidate. -/
def bits : Test Bits where
  compare x y :=
    let r := Physical.compare x y
    (r.1,4*(r.2+y.length+1))
  correct x y := (compare_spec x y).1

def Fits (z : Test R) (l : List R) (q : ℕ) :=
  ∀ x, ∀ y ∈ l, (z.compare x y).2 ≤ q

theorem charged_fits [DecidableEq R] (q : ℕ) (l : List R) : (charged q).Fits l q :=
  fun _ _ _ => le_rfl

theorem bits_fit {l : List Bits} (h : ∀ y ∈ l, y.length ≤ n) : bits.Fits l (20*(n+1)) := by
  intro x y hy
  change 4*((Physical.compare x y).2+y.length+1) ≤ _
  have := h y hy
  have := (compare_spec x y).2
  omega

end Test

structure Bill where
  calls : ℕ
  work : ℕ
  digits : ℕ

namespace Bill
def nil : Bill := ⟨0,0,0⟩
def plus (a b : Bill) : Bill :=
  ⟨a.calls+b.calls,a.work+b.work,a.digits+b.digits⟩

def Bounded (v : Bill) (n q : ℕ) :=
  v.calls ≤ n ∧ v.work ≤ v.calls*q ∧ v.digits ≤ v.calls

theorem zero : nil.Bounded 0 q := ⟨le_rfl,Nat.zero_le _,le_rfl⟩
theorem add {a b : Bill} {m : ℕ} (ha : a.Bounded m q) (hb : b.Bounded n q) :
    (a.plus b).Bounded (m+n) q := by
  have h := Nat.add_le_add ha.2.1 hb.2.1
  rw [←add_mul] at h
  exact ⟨Nat.add_le_add ha.1 hb.1,h,Nat.add_le_add ha.2.2 hb.2.2⟩

theorem mono {a : Bill} {m : ℕ} (h : a.Bounded n q) (le : n ≤ m) :
    a.Bounded m q := ⟨h.1.trans le,h.2⟩

end Bill

def search (t : Test R) (r : R) : List R → Bits × Bill
  | [] => ([],.nil)
  | x::l =>
    let p := t.compare r x
    if p.1 then ([],⟨1,p.2,0⟩)
    else
      let z := search t r l
      (true::z.1,Bill.plus ⟨1,p.2,1⟩ z.2)

theorem ordinal [DecidableEq R] (t : Test R) (r : R) (l : List R) :
    (search t r l).1 = num (l.idxOf r) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : r=x
    · subst x
      simp [search,t.correct,num]
    · simp [search,t.correct,h,Ne.symm h,ih,num]

theorem search_bound (t : Test R) (r : R) (l : List R) (h : t.Fits l q) :
    (search t r l).2.Bounded l.length q ∧
    (search t r l).2.digits = (search t r l).1.length := by
  induction l with
  | nil => exact ⟨Bill.zero,rfl⟩
  | cons x l ih =>
    have small := h r x List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun i j m => h i j (List.mem_cons_of_mem _ m))
    rw [search,List.length_cons]
    split
    · exact ⟨⟨Nat.succ_pos _,small.trans_eq (one_mul _).symm,Nat.zero_le _⟩,rfl⟩
    · rw [add_comm l.length]
      exact ⟨Bill.add ⟨le_rfl,small.trans_eq (one_mul _).symm,le_rfl⟩ b,
        by simp only [Bill.plus,List.length_cons,c,add_comm 1]⟩

/-- One call per occurrence. The first components are the data.
Second components are counters never examined by the computation. -/
def scan (f : A → B × Bill) : List A → List B × Bill
  | [] => ([],.nil)
  | x::l =>
    let u := f x
    let r := scan f l
    (u.1::r.1,u.2.plus r.2)

theorem scan_map (f : A → B × Bill) (l : List A) :
    (scan f l).1 = l.map (fun x => (f x).1) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [scan,ih,List.map_cons]

theorem scan_bound (f : A → B × Bill) (l : List A) (slots : A → ℕ)
    (each : ∀ x, (f x).2.Bounded (slots x*n) q) :
    (scan f l).2.Bounded ((l.map slots).sum*n) q := by
  induction l with
  | nil => simpa [scan] using (Bill.zero (q:=q))
  | cons x l ih =>
    rw [scan,List.map_cons,List.sum_cons,add_mul]
    exact Bill.add (each x) ih

end ThinMatmul.WordRAM.Flat.Freeze

namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {R A B : Type} {q : ℕ}

def labelled (t : Test R) (l : List R) (f : A → R) (x : A) : (A × ℕ) × Bill :=
  let p := search t (f x) l
  ((x,p.1.length),p.2)

def number (t : Test R) (l : List R) : Gate Int R → Move × Bill
  | .clear x =>
    let u := search t x l
    (.clear u.1.length,u.2)
  | .add x y =>
    let u := search t x l
    let v := search t y l
    (.add u.1.length v.1.length,u.2.plus v.2)
  | .sub x y =>
    let u := search t x l
    let v := search t y l
    (.sub u.1.length v.1.length,u.2.plus v.2)
  | .scale _ _ => (.nop,.nil)

theorem number_bound (t : Test R) (l : List R) (h : t.Fits l q) (g : Gate Int R) :
    (number t l g).2.Bounded ((refs g).length*l.length) q := by
  have ok (r : R) := (search_bound t r l h).1
  cases g with
  | clear i => simpa [number,refs] using ok i
  | add i j | sub i j =>
    simpa [number,refs,two_mul] using (Bill.add (ok i) (ok j))
  | scale => simpa [number,refs] using (Bill.zero (q:=q))

theorem slots (g : List (Gate Int R)) :
    (g.map (fun x => (refs x).length)).sum = (g.flatMap refs).length := by
  simp only [List.length_flatMap]

variable (P : Network Int A B) (t : Test P.Reg)

/-- The two port scans read each port map once, in addition to the
initial collection of names. The ordinal pass emits exactly the
three fields of a Listing. The physical pass handles the port label
and opcode bits. -/
def run : Listing A B × Bill :=
  let l := names P
  let a := scan (labelled t l P.input) P.inputs.entries
  let b := scan (number t l) P.gates
  let c := scan (labelled t l P.output) P.outputs.entries
  (⟨a.1,b.1,c.1⟩,(a.2.plus b.2).plus c.2)

theorem run_eq : (run P t).1 = freeze P := by
  let _ := P.eqReg
  have num (x : P.Reg) : (search t x (names P)).1.length = index P x := by
    rw [ordinal,num_size];rfl
  have g : (fun i => (number t (names P) i).1) = instruction (index P) := by
    funext i
    cases i <;> simp only [number,instruction,num]
  simp only [run,scan_map,g,labelled,num,freeze]

theorem run_bound (h : t.Fits (names P) q) :
    (run P t).2.Bounded ((names P).length^2) q := by
  let l := names P
  have bound {X : Type} (xs : List X) (f : X → P.Reg) :
      (scan (labelled t l f) xs).2.Bounded (xs.length*l.length) q := by
    have a := scan_bound (labelled t l f) xs (fun _ => 1)
      (n:=l.length) (q:=q) (fun x => by
        rw [one_mul]; exact (search_bound t (f x) l h).1)
    simpa only [List.map_const',List.sum_replicate_nat,mul_one] using a
  have b := scan_bound (number t l) P.gates (fun g => (refs g).length)
    (number_bound t l h)
  have z := Bill.add (Bill.add (bound P.inputs.entries P.input) b)
    (bound P.outputs.entries P.output)
  rw [slots,←add_mul,←add_mul] at z
  have e : P.inputs.entries.length+(P.gates.flatMap refs).length +
      P.outputs.entries.length = l.length := by simp only [l,names,List.length_append,List.length_map]
  rw [e,←sq] at z
  exact z

end ThinMatmul.WordRAM.Flat.Freeze

namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {R A B : Type} {q n : ℕ}

theorem Test.independent (a b : Test R) (r : R) (l : List R) :
    (search a r l).2.calls = (search b r l).2.calls ∧
    (search a r l).2.digits = (search b r l).2.digits := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons y l ih =>
    by_cases h : r=y
    · simp only [search,ite_eq_left ((a.correct r y).mpr h),ite_eq_left ((b.correct r y).mpr h)]
      exact ⟨trivial,trivial⟩
    · simp only [search,ite_eq_right (mt (a.correct r y).mp h),
        ite_eq_right (mt (b.correct r y).mp h),Bill.plus,ih.1,ih.2,and_self]

variable (P : Network Int A B) (t : Test P.Reg)

/-- A sequential pass over the source builds the occurrence list,
a second pass numbers each occurrence and materializes the ordinals.
q is the cost budget for one raw port lookup, register access or
copy. The metered comparison charges are in work. Eight traversals
per tested name cover rematerializing candidates, testing list
boundaries and restoring the scan head. -/
def price (q : ℕ) :=
  let b := (run P t).2
  b.work + 8*b.digits + 8*(q+1)*(b.calls + 8*(freeze P).size + 1)

theorem bill_bound (fit : t.Fits (names P) q) (le : (freeze P).size ≤ n) :
    (run P t).2.calls ≤ 4*n^2 ∧ (run P t).2.digits ≤ 4*n^2 ∧
    price P t q ≤ 256*(q+1)*(n+1)^2 := by
  let v := (run P t).2
  have width := (short_names P).trans (Nat.mul_le_mul_left 2 le)
  obtain ⟨cnt,work,dig⟩ := run_bound P t fit
  have a : v.calls ≤ 4*n^2 := cnt.trans ((Nat.pow_le_pow_left width 2).trans_eq (by ring))
  have b : v.digits ≤ 4*n^2 := dig.trans a
  have c : v.work ≤ 4*n^2*q := work.trans (Nat.mul_le_mul_right _ a)
  have d := Nat.mul_le_mul_left (8*(q+1)) (Nat.add_le_add_right
    (Nat.add_le_add a (Nat.mul_le_mul_left 8 le)) 1)
  refine ⟨a,b,(Nat.add_le_add (Nat.add_le_add c (Nat.mul_le_mul_left _ b)) d).trans ?_⟩
  nlinarith only [Nat.zero_le n,Nat.zero_le q,Nat.zero_le (n*q),Nat.zero_le (n^2*q),
    Nat.zero_le (n^2)]

def ordinary (q : ℕ) : Test P.Reg := @Test.charged P.Reg P.eqReg q

theorem ordinary_bound (q : ℕ) (le : (freeze P).size ≤ n) :
    price P (ordinary P q) q ≤ 256*(q+1)*(n+1)^2 :=
  (bill_bound P _ (@Test.charged_fits _ P.eqReg _ _) le).2.2

end ThinMatmul.WordRAM.Flat.Freeze

namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {R A B : Type} {n : ℕ}

namespace Test

/-- A concrete test can encode labels on demand. It charges both
encodings even when one could be retained from the preceding step. -/
def encoded (u : Physical.Port R) : Test R where
  compare x y :=
    let z := bits.compare (u.put x) (u.put y)
    (z.1,u.write x+u.write y+z.2)
  correct _ _ := (bits.correct _ _).trans u.inj.eq_iff

def allowance (u : Physical.Port R) := 2*u.price+20*(u.width+1)

theorem encoded_fits (u : Physical.Port R) (l : List R) : (encoded u).Fits l (allowance u) := by
  intro x y _
  have a := bits_fit (l:=[u.put y]) (n:=u.width)
    (by intro z h; rw [List.mem_singleton.mp h];exact u.fit _)
  exact Nat.add_le_add ((Nat.add_le_add (u.write_le x) (u.write_le y)).trans_eq
    (two_mul _).symm) (a _ _ List.mem_cons_self)
end Test

theorem bit_bound (P : Network Int A B) (u : Physical.Port P.Reg) (le : (freeze P).size ≤ n) :
    price P (Test.encoded u) (Test.allowance u) ≤
      256*(Test.allowance u+1)*(n+1)^2 :=
  (bill_bound P _ (Test.encoded_fits u _) le).2.2

theorem emitted [DecidableEq B] (P : Network Int A B) (t : Test P.Reg)
    (f : Physical.Port A) (g : Physical.Port B) :
    materialize f g (run P t).1 = Straight.Emit.lower P := by
  rw [run_eq,materialize_eq,frozen]

end ThinMatmul.WordRAM.Flat.Freeze

namespace ThinMatmul.WordRAM.Flat.Freeze
open Physical Transpose
variable {R A B : Type}

def rendered (f : R → Bits) (inj : Function.Injective f) : Test R where
  compare x y := Test.bits.compare (f x) (f y)
  correct _ _ := (Test.bits.correct ..).trans inj.eq_iff

/-- The input consists of already materialized bit labels. The source
size charges every occurrence, rather than just distinct addresses.
The cost of computing a label from a higher-level name is separate. -/
def rawLength (P : Network Int A B) (f : P.Reg → Bits) : ℕ :=
  (freeze P).size + ((names P).map fun i => (f i).length).sum

theorem raw_bound (P : Network Int A B) (f : P.Reg → Bits) (inj : Function.Injective f) :
    let n := rawLength P f
    price P (rendered f inj) (20*(n+1)) ≤ 5376*(n+1)^3 := by
  intro n
  have bound : ∀ x ∈ (names P).map f, x.length ≤ n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have h : (f y).length ≤ ((names P).map fun t => (f t).length).sum :=
      List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨y,hy,rfl⟩)
    exact h.trans (Nat.le_add_left ..)
  have test : (rendered f inj).Fits (names P) (20*(n+1)) := by
    intro x y hy
    exact Test.bits_fit bound _ _ (List.mem_map_of_mem hy)
  have h := (bill_bound P _ test (n:=n) (Nat.le_add_right ..)).2.2
  apply h.trans
  nlinarith only [Nat.zero_le ((n+1)^2*n)]

end ThinMatmul.WordRAM.Flat.Freeze
