import ChainResetPort

/-!
# Coordinate heights in the local charts of a window

The height of a chart correction is controlled by its active matrices.
The other roots never enter the estimate. A single local operator with
entries bounded by 2^b costs b + 2k + u bits when the order is at most
2^k and each row sees at most 2^u columns.
-/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge
open IntegralAlgebra SpareCopies Window
open SmoothOrders (orders)
open scoped Classical
noncomputable section
variable {m b c k u P Q B : ℕ} {S T X : Type} {I : X → Type}

abbrev Small (b : ℕ) (z : E m) := Height (orders m) z (2^b)
def Entries (b : ℕ) (f : Op (E m) S) := ∀ i j, Small b (f (Layer.delta i) j)
def Cost (b : ℕ) (f : Op (E m) S) :=
  ∀ (t : ℕ) (v : S → E m), (∀ i, Small t (v i)) → ∀ i, Small (t+b) (f v i)
def Both (b : ℕ) (f : Iso (E m) S) := Cost b f.f ∧ Cost b f.g
def Diag (b : ℕ) (F : Diagonal (E m) I) := ∀ x, Both b (F x)
def Coeffs (b : ℕ) (F : Diagonal (E m) I) :=
  ∀ x, Entries b (F x).f ∧ Entries b (F x).g

theorem one (m b : ℕ) : Small b (1 : E m) :=
  fun i => (tower_one m i).trans (Nat.one_le_pow _ _ (by decide))

theorem neg {x : E m} (h : Small b x) : Small b (-x) := by
  intro i
  erw [coord_neg (R := E m) (tower m).D i x,Int.natAbs_neg]
  exact h i

theorem weaken {x : E m} (h : Small b x) (le : b ≤ c) : Small c x :=
  h.weaken (Nat.pow_le_pow_right (by decide) le)

theorem Cost.id (m : ℕ) (S : Type) : Cost 0 (id : Op (E m) S) := fun _ _ h => h

theorem Cost.comp {f g : Op (E m) S} (hf : Cost b f) (hg : Cost c g) :
    Cost (b+c) (f ∘ g) := by
  intro t v h i
  exact weaken (hf (t+c) _ (hg t v h) i) (by omega)

theorem Cost.entry {f : Op (E m) S} (hf : Cost b f) [DecidableEq S] (i j : S) :
    Small b (f (Layer.delta i) j) := by
  rw [← Nat.zero_add b]
  apply hf 0
  intro a
  unfold Layer.delta
  split
  · exact one m _
  · exact Height.zero _ _

theorem Both.power {f : Iso (E m) S} (hf : Both b f) (j : ℕ) :
    Both (j*b) (f.power j) := by
  induction j with
  | zero => rw [Nat.zero_mul]; exact ⟨Cost.id _ _, Cost.id _ _⟩
  | succ j ih =>
    rw [Nat.succ_mul]
    refine ⟨?_,ih.2.comp hf.2⟩
    rw [Nat.add_comm]
    exact hf.1.comp ih.1

theorem Diag.parts {F : Diagonal (E m) I} (hf : Diag b F) : Both b (onParts F) :=
  ⟨fun t v h i => (hf i.1).1 t (part v i.1) (fun j => h ⟨i.1,j⟩) i.2,
   fun t v h i => (hf i.1).2 t (part v i.1) (fun j => h ⟨i.1,j⟩) i.2⟩

theorem Diag.after {F G : Diagonal (E m) I} (hf : Diag b F) (hg : Diag c G) :
    Diag (b+c) (Window.after F G) := by
  intro x
  refine ⟨(hf x).1.comp (hg x).1,?_⟩
  rw [Nat.add_comm]
  exact (hg x).2.comp (hf x).2

theorem Diag.unit (m : ℕ) (I : X → Type) : Diag 0 (Window.unit (E m) I) :=
  fun _ => ⟨Cost.id _ _,Cost.id _ _⟩

theorem Entries.cost (hm : 0 < m) (order : m ≤ 2^k) {f : Op (E m) S}
    (hf : Entries b f) (lin : Linear f) (xs : S → List S)
    (size : ∀ s, (xs s).length ≤ 2^u) (locality : ∀ s, Local f s (xs s)) :
    Cost (b+2*k+u) f := by
  intro t v h i
  rw [← row_sum f lin i (xs i) (locality i) v]
  have bound := Height.sum (Panel.uniq (xs i)) (fun j => f (Layer.delta j) i * v j)
    (fun j => product_bits hm order (hf j i) (h j))
  refine bound.weaken ?_
  have small := (Panel.uniq_length (xs i)).trans (size i)
  refine (Nat.mul_le_mul_right _ small).trans ?_
  rw [← Nat.pow_add,show u+(b+t+2*k) = t+(b+2*k+u) by omega]

theorem Coeffs.diag (hm : 0 < m) (order : m ≤ 2^k) {F : Diagonal (E m) I}
    (p : Parts I P) (size : P ≤ 2^u) (h : Coeffs b F) : Diag (b+2*k+u) F := by
  intro x
  have all (f : Op (E m) (I x)) (hf : Entries b f) (lin : Linear f) :
      Cost (b+2*k+u) f := by
    apply hf.cost hm order lin (fun _ => (p.rows x).entries) (fun _ => (p.small x).trans size)
    intro _ v w eq
    rw [show v = w from funext fun i => eq i ((p.rows x).covers i)]
  exact ⟨all _ (h x).1 (F x).lf,all _ (h x).2 (F x).lg⟩

def RowBits (b : ℕ) (r : Layer.Row (E m) S P) :=
  ∀ e ∈ r.main :: r.extra, Small b e.2

theorem RowBits.map {r : Layer.Row (E m) S P} (a : RowBits b r) (f : S → T) :
    RowBits b (r.map f) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|hit
  · exact a r.main List.mem_cons_self
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit
  exact a j (List.mem_cons_of_mem _ hj)

theorem RowBits.weaken {r : Layer.Row (E m) S P} (a : RowBits b r) (le : b ≤ c) :
    RowBits c r := fun e he => Edge.weaken (a e he) le

variable {past : List (Op (E m) S)} {chart : Chart (E m) S P Q}

def Factors (b : ℕ) : {l : List (Op (E m) S)} → chart.Factors l → Prop
  | _, .nil => True
  | _, .cons t ts => Coeffs b t.D ∧ Factors b ts

theorem past_diag (hm : 0 < m) (order : m ≤ 2^k) (size : P ≤ 2^u)
    {d : chart.Factors past} (h : Factors b d) :
    Diag (past.length * (b+2*k+u)) d.product.D := by
  induction d with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Diag.unit m chart.I
  | cons t ts ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (Coeffs.diag hm order chart.parts size h.1).after (ih h.2)

variable {R : S → S → Prop} {a : Action (E m) S} {s : S}

def ViewBits (b : ℕ) (d : View P Q R past a s) :=
  Factors b d.past ∧ Coeffs b d.c.move.diag ∧ Entries b d.c.move.spill

theorem row (hm : 0 < m) (order : m ≤ 2^k) (size : P ≤ 2^u) (near : Q*P ≤ 2^u)
    {d : View P Q R past a s} (h : ViewBits b d) :
    RowBits ((2*past.length+2)*(b+2*k+u)) d.row := by
  have before := past_diag hm order size h.1
  have current := Coeffs.diag hm order d.c.parts size h.2.1
  have off := Entries.cost hm order h.2.2 d.c.move.linear
    (fun i => d.c.parts.slots (d.c.move.near i.fst))
    (fun i => ((d.c.parts.size _).trans (Nat.mul_le_mul_right _ (d.c.move.short _))).trans near)
    (Window.restrict d.c.parts d.c.move.reads)
  have active := before.parts.1.comp (off.comp (before.after current).parts.2)
  unfold View.row Chart.row
  apply RowBits.map
  intro e he
  rcases List.mem_cons.mp he with rfl|hit
  · exact one m _
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
  let _ := d.c.eq
  apply weaken (active.entry j d.i)
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

def Views (b : ℕ) : {l : List (Action (E m) S)} → {q : List (Op (E m) S)} →
    Sequence P Q R q l → Prop
  | _, _, .nil => True
  | _, _, .cons v t => (∀ s, ViewBits b (v s)) ∧ Views b t

theorem corrections (hm : 0 < m) (order : m ≤ 2^k) (size : P ≤ 2^u) (near : Q*P ≤ 2^u)
    {l : List (Action (E m) S)} {d : Sequence P Q R past l} (h : Views b d) :
    ∀ f ∈ d.program, EdgeBits m ((2*(past.length+l.length))*(b+2*k+u)) f := by
  induction d with
  | nil => intro _ h; contradiction
  | @cons p a l v t ih =>
    intro f hf
    rw [Sequence.program,List.mem_append,List.mem_singleton] at hf
    rcases hf with hit|rfl
    · have e := ih h.2 f hit
      rwa [List.length_append,List.length_singleton,
        show p.length + 1 + l.length = p.length + (a::l).length by simp; omega] at e
    intro i
    exact (row hm order size near (h.1 i)).weaken
      (Nat.mul_le_mul_right _ (by rw [List.length_cons]; omega))

end
end ThinMatmul.ChainRows.Prefix.Machine.Edge
