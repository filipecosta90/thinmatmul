import StraightCatalogBase

/-! Finite register names, sparse integer tables and finite tests for the one-factor seed. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra Layer WindowPower GradedExpansion.Plan
variable {n m P : ℕ} {A B S : Type}

/-- Only a list and a size certificate, with no closure in the table. -/
structure Table (n : ℕ) (A : Type) where
  entries : List A
  len : entries.length = n

def Table.read (t : Table n A) (i : Fin n) : A :=
  t.entries[i.val]'(t.len.symm ▸ i.isLt)
def tab (f : Fin n → A) : Table n A := ⟨List.ofFn f,List.length_ofFn⟩
@[simp] theorem read_tab (f : Fin n → A) : (tab f).read = f := by
  funext i; simp [tab,Table.read]

def addr [DecidableEq A] (s : Schedule A) (i : A) : Fin s.size :=
  ⟨s.entries.idxOf i,List.idxOf_lt_length_of_mem (s.covers i)⟩

def get [DecidableEq A] (s : Schedule A) (t : Table s.size B) (i : A) :=
  t.read (addr s i)
def record (s : Schedule A) (f : A → B) := tab fun i : Fin s.size => f (s.entries.get i)
@[simp] theorem get_record [DecidableEq A] (s : Schedule A) (f : A → B) :
    get s (record s f) = f := by
  funext i
  simp only [record,get,read_tab]
  exact congrArg f (List.getElem_idxOf (List.idxOf_lt_length_of_mem (s.covers i)))

def enum [DecidableEq A] (s : Schedule A) (nd : s.entries.Nodup) : A ≃ Fin s.size where
  toFun := addr s
  invFun i := s.entries.get i
  left_inv i := List.getElem_idxOf (List.idxOf_lt_length_of_mem (s.covers i))
  right_inv i := by
    apply Fin.ext
    exact nd.idxOf_getElem i.val i.isLt

theorem enum_entries [DecidableEq A] (s : Schedule A) (nd : s.entries.Nodup) :
    s.entries.map (enum s nd) = (Schedule.fin s.size).entries := by
  change _ = List.finRange _
  apply List.ext_getElem
  · simp [Schedule.size]
  intro i h h'
  rw [List.getElem_map,List.getElem_finRange]
  exact (enum s nd).apply_symm_apply ⟨i,by simpa using h'⟩

abbrev Coeff (m : ℕ) := Table (Fourier.rank (orders m)) ℤ
def pack (x : E m) : Coeff m := tab fun i => (tower m).D.coord i x
def unpack (t : Coeff m) : E m :=
  sumOn (List.finRange _) fun i => (tower m).D.base i * (tower m).D.embed (t.read i)
@[simp] theorem unpack_pack (x : E m) : unpack (m:=m) (pack (m:=m) x) = x := by
  simp only [unpack,pack,read_tab]
  exact (tower m).D.expand x

abbrev Code (m n P : ℕ) := List (Table n (Row (Coeff m) (Fin n) P))
def expand (r : Row (Coeff m) (Fin n) P) : Row (E m) (Fin n) P :=
  ⟨(r.main.1,unpack (m:=m) r.main.2),r.extra.map (fun p => (p.1,unpack (m:=m) p.2)),
    by rw [List.length_map]; exact r.fit⟩

def read (c : Code m n P) : List (Step (E m) (Fin n) P) :=
  c.map fun t => expand (m:=m) ∘ t.read

def compress (r : Row (E m) (Fin n) P) : Row (Coeff m) (Fin n) P :=
  ⟨(r.main.1,pack (m:=m) r.main.2),r.extra.map (fun p => (p.1,pack (m:=m) p.2)),
    by rw [List.length_map]; exact r.fit⟩

@[simp] theorem expand_compress (r : Row (E m) (Fin n) P) :
    expand (m:=m) (compress (m:=m) r) = r := by
  simp [expand,compress,Function.comp_def]

def changeSlots {K : Type} (e : S ≃ Fin n) (f : Step K S P) : Step K (Fin n) P :=
  fun i => (f (e.symm i)).map e
def store (e : S ≃ Fin n) (fs : List (Step (E m) S P)) : Code m n P :=
  fs.map fun f => tab (compress (m:=m) ∘ changeSlots e f)
@[simp] theorem read_store (e : S ≃ Fin n) (fs : List (Step (E m) S P)) :
    read (m:=m) (store (m:=m) e fs) = fs.map (changeSlots e) := by
  simp [read,store,Function.comp_def]

theorem execute {K : Type} [Lean.Grind.CommRing K] (e : S ≃ Fin n) (fs : List (Step K S P))
    (x : Fin n → K) (v : S → K) (h : ∀ i, x (e i) = v i) (j : S) :
    Layer.run (fs.map (changeSlots e)) x (e j) = Layer.run fs v j := by
  induction fs generalizing x v with
  | nil => exact h j
  | cons f fs ih =>
    rw [List.map_cons]
    exact ih (applyStep (changeSlots e f) x) (applyStep f v) (by
      intro i
      simp only [applyStep,changeSlots,Equiv.symm_apply_apply,Row.eval_map]
      rw [show x ∘ e = v from funext h])

structure Mask (n : ℕ) where
  lo : ℕ
  hi : ℕ
  τ : ℕ
  positive : 0 < τ
  grade : Table n ℚ
  ticks : List Bool

def Mask.band (w : Mask n) : Band (Fin n) ℚ :=
  ⟨w.lo,w.hi,w.τ,w.positive,w.grade.read,fun i => w.ticks[i]?.getD false⟩
def capture (e : S ≃ Fin n) (d : ℕ) (b : Band S ℚ) : Mask n :=
  ⟨b.lo,b.hi,b.τ,b.positive,tab (b.grade ∘ e.symm),(List.range d).map b.charge⟩

end ThinMatmul.BudgetTransfer.Flat
