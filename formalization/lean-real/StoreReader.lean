import StoreImage
import PowerInstall

/-! Read the three lists through the decoded string. Validity is
a proof erased at compilation. In particular the program need not
decide an existential quantifier over a real aspect. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 5000
namespace ThinMatmul.WordRAM.Literal
open BudgetTransfer Cascade.Compile Guarded
open BudgetTransfer.Flat.Stored
variable {n C L : ℕ}

def Good (C L : ℕ) (r : Rows n) : Prop := ∃ ρ : ℝ, (Flat.Book.mk (Flat.depths n) r).Valid C L ρ

def pull (N : ℕ) (p : Rows n) (h : Good C L p) : Shelf n N C L :=
  let b := Flat.Book.mk (Flat.depths n) p
  let pages : Flat.Pages n N := ⟨Flat.tab fun i => b.row (Flat.depthIndex i)⟩
  ⟨pages,by
    obtain ⟨ρ,ok⟩ := h
    refine ⟨ρ,ok.large,ok.time,ok.reserve,ok.lo,ok.hi,?_⟩
    intro i
    simp only [pages,Flat.read_tab]
    exact ok.rows _⟩

def sourceRows (s : Station n C L) : Rows n :=
  (Flat.flatten s.cat).entries

theorem good (s : Station n C L) : Good C L (sourceRows s) :=
  ⟨s.label,Flat.flatten_valid s.cat⟩

theorem pull_eq (s : Station n C L) (N : ℕ) :
    pull N (sourceRows s) (good s) = store N s := by
  apply Subtype.ext
  change Flat.Pages.mk (Flat.tab fun i : Flat.PageIndex n N =>
    (Flat.flatten s.cat).row (Flat.depthIndex i)) = Flat.truncate s.cat N
  simp only [Flat.flatten,Flat.Book.row,Flat.get_record,Flat.truncate]

def All (C L : ℕ) (l : List (Rows n)) : Prop := ∀ r ∈ l, Good C L r

def slice (N : ℕ) (l : List (Rows n)) (cert : All C L l) : List (Shelf n N C L) :=
  l.pmap (pull N) cert

theorem checked (u : List (Station n C L)) : All C L (u.map sourceRows) := by
  intro r hr
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
  exact good s

theorem slice_eq (N : ℕ) (u : List (Station n C L)) :
    slice N (u.map sourceRows) (checked u) = u.map (store N) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change pull N (sourceRows a) (good a) :: slice N (u.map sourceRows) (checked u) = _
    rw [ih,pull_eq,List.map_cons]

structure Valid (p : BudgetTransfer.Flat.Stored.Image) : Prop where
  top : All p.C p.L p.topRows
  mid : All p.C p.L p.midRows
  bot : All p.C p.L p.botRows

def picture (s : Graded) : BudgetTransfer.Flat.Stored.Image :=
  ⟨s.data.n,s.data.mid,s.data.bot,s.data.J,s.data.L,s.rate,
    s.data.table.top.map sourceRows,s.data.table.mid.map sourceRows,s.data.table.bot.map sourceRows⟩

theorem valid (s : Graded) : Valid (picture s) := ⟨checked _,checked _,checked _⟩

def pages (p : BudgetTransfer.Flat.Stored.Image) (h : Valid p) (N : ℕ) : Shared p.n p.mid p.bot N p.C p.L :=
  ⟨slice N p.topRows h.top,slice N p.midRows h.mid,slice N p.botRows h.bot⟩

theorem recover (s : Graded) (N : ℕ) :
    pages (picture s) (valid s) N = share s.data N := by
  simp only [pages,picture,share,slice_eq]

end ThinMatmul.WordRAM.Literal
