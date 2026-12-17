import ChainEdge

/-!
# Heights of the two rounds of window shears

A shear uses an entry of a power of one matrix or its inverse.
The simultaneous execution on different roots and label tuples
makes no products of these entries. Both signed swaps cost zero bits.
-/
namespace ThinMatmul.ChainRows.Prefix.Machine.Edge
open IntegralAlgebra SpareCopies WindowShear
open Layer (Row Step Full Wire Bias)
noncomputable section
variable {m b c k u P Q h B : ℕ} {S T : Type} {l : List (Root (E m) P)}

def MatrixBits (b : ℕ) : (l : List (Root (E m) P)) → Matrices l → Prop
  | [], _ => True
  | _::l, a => Coeffs b a.1 ∧ MatrixBits b l a.2

def Rates (b : ℕ) : (l : List (Root (E m) P)) → Matrices l → Prop
  | [], _ => True
  | _::l, a => Diag b a.1 ∧ Rates b l a.2

theorem MatrixBits.rates (hm : 0 < m) (order : m ≤ 2^k) (size : P ≤ 2^u)
    {a : Matrices l} (ha : MatrixBits b l a) : Rates (b+2*k+u) l a := by
  induction l with
  | nil => trivial
  | cons r l ih => exact ⟨Coeffs.diag hm order r.parts size ha.1, ih ha.2⟩

theorem Rates.unit (l : List (Root (E m) P)) : Rates 0 l (tensorUnit l) := by
  induction l with
  | nil => trivial
  | cons r l ih => exact ⟨Diag.unit m r.I, ih⟩

theorem Rates.after {a d : Matrices l} (ha : Rates b l a) (hd : Rates c l d) :
    Rates (b+c) l (tensorAfter l a d) := by
  induction l with
  | nil => trivial
  | cons _ l ih => exact ⟨ha.1.after hd.1, ih ha.2 hd.2⟩

theorem product (hm : 0 < m) (order : m ≤ 2^k) (size : P ≤ 2^u)
    {ds : List (Labels l → Matrices l)}
    (h : ∀ a ∈ ds, ∀ z, MatrixBits b l (a z)) (x : Labels l) :
    Rates (ds.length*(b+2*k+u)) l (productChoice l ds x) := by
  induction ds with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact Rates.unit l
  | cons a ds ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((h a List.mem_cons_self x).rates hm order size).after
      (ih fun f hf => h f (List.mem_cons_of_mem _ hf))

theorem single (s : S) (a : E m) (ha : Small b a) :
    RowBits b (Row.single (P := P) s a) := by
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact ha

theorem cross [DecidableEq S] (s : Schedule S) (fit : s.size ≤ P) (z : Slots h S)
    {a : E m} (sign : a = 1 ∨ a = -1) {f : Op (E m) S} (cost : Cost b f)
    (src : Fin (h+1)) :
    RowBits b (Layer.cross s fit z 1 a f src) := by
  intro e he
  rcases List.mem_cons.mp he with rfl|he
  · exact one m b
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  change Small b (a * f (Layer.delta j) z.2)
  rcases sign with rfl|rfl
  · rw [Lean.Grind.Semiring.one_mul]; exact cost.entry _ _
  rw [Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul]
  exact neg (cost.entry _ _)

theorem axis (a : Root (E m) P) (h p : ℕ) (dir : Bool) (ha : Diag b a.matrix) :
    EdgeBits m ((h+1)*b) (a.axis h p 1 dir).step := by
  intro z
  apply RowBits.map
  let x := z.2.1
  let _ := a.eq x
  let y : Slots h (a.I x) := (z.1,z.2.2)
  change RowBits _ ((a.part h p 1 dir x).step y)
  cases dir
  · change RowBits _ ((Layer.down (a.matrix x) (a.rows x) (a.fit x) h p 1).step y)
    simp only [Layer.down]
    split
    · exact (cross _ _ _ (.inr rfl) ((ha x).power y.1.val).2 _).weaken
        (Nat.mul_le_mul_right _ y.1.isLt.le)
    exact single _ _ (one m _)
  · change RowBits _ ((Layer.up (a.matrix x) (a.rows x) (a.fit x) h p 1).step y)
    simp only [Layer.up]
    split
    · exact (cross _ _ _ (.inl rfl) ((ha x).power (y.1.val+1)).1 _).weaken
        (Nat.mul_le_mul_right _ y.1.isLt)
    exact single _ _ (one m _)

variable (bias : Bias ℝ) (h p : ℕ) (dir : Bool)

theorem selected_bits {D : Matrices l} (cost : Rates b l D) :
    ∀ f ∈ (selected bias h p dir l D).steps, EdgeBits m ((h+1)*b) f := by
  induction l with
  | nil => intro _ h; contradiction
  | cons a l ih =>
    intro f hf z
    let r := {a with matrix := D.1}
    change f ∈ List.append ((selected bias h p dir l D.2).steps.map Full.inner)
      [Full.outer (r.axis h p 1 dir).step] at hf
    rcases List.mem_append.mp hf with hit|hit
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hit
      exact RowBits.map (ih cost.2 g hg z.2) (fun j => (z.1,j))
    obtain rfl := List.mem_singleton.mp hit
    exact RowBits.map (axis r h p dir cost.1 z.1) (fun i => (i,z.2))

theorem varied {D : Labels l → Matrices l} (cost : ∀ x, Rates b l (D x)) :
    ∀ f ∈ (varyShear bias h l D p dir).steps, EdgeBits m ((h+1)*b) f := by
  intro f hf i
  obtain ⟨g,hg,e⟩ := route_row _ _ _ (fun x => selected_length bias h p dir l (D x)) f hf i
  rw [e]
  exact selected_bits bias h p dir (cost _) g hg i

theorem signed (l : List (Factor (E m))) (z : cells (h+1) l) :
    ∃ a, Wire.swaps h p l z = some a ∧ (a.2 = 1 ∨ a.2 = -1) := by
  induction l with
  | nil => exact ⟨((),1),rfl,.inl rfl⟩
  | cons a l ih =>
    obtain ⟨v,hv,s⟩ := ih z.2
    change ∃ a, Wire.product (Wire.swapWire p) (Wire.swaps h p l) z = some a ∧ (a.2 = 1 ∨ a.2 = -1)
    simp only [Wire.product, Wire.swapWire,hv,Option.bind_eq_bind,Option.bind_some]
    split <;> rcases s with e|e <;>
      simp [e,Lean.Grind.Ring.neg_mul,Lean.Grind.Semiring.one_mul,show - -(1:E m) = 1 by grind]

theorem swap (l : List (Factor (E m))) :
    ∀ f ∈ (Wire.block (P:=P) bias (Wire.swaps h p l)).steps, EdgeBits m B f := by
  intro f hf z
  obtain rfl := List.mem_singleton.mp hf
  obtain ⟨a,ha,sign⟩ := signed h p l z
  change RowBits B (Row.single (P:=P) ((Wire.swaps h p l z).getD (z,0)).1
    ((Wire.swaps h p l z).getD (z,0)).2)
  rw [ha]
  apply single
  change Small B a.2
  rcases sign with e|e <;> rw [e]
  · exact one m B
  exact neg (one m B)

theorem round {D : Labels l → Matrices l} (cost : ∀ x, Rates b l (D x)) :
    ∀ a ∈ varyRound bias h l D p, ∀ f ∈ a.steps, EdgeBits m ((h+1)*b) f := by
  intro a ha
  simp only [varyRound,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl
  · exact swap bias h p _
  · exact varied bias h p true cost
  · exact varied bias h p false cost
  · exact varied bias h p true cost

theorem shears {D : Labels l → Matrices l} (cost : ∀ x, Rates b l (D x))
    (wide : P ≤ Q) :
    ∀ f ∈ widenSteps wide (Layer.Program.steps (varyBlocks bias h l D)), EdgeBits m ((h+1)*b) f := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨a,ha,ga⟩ := List.mem_flatMap.mp hg
  rcases List.mem_append.mp ha with ha|ha
  · exact round bias h 0 cost a ha g ga
  exact round bias h 1 cost a ha g ga

end
end ThinMatmul.ChainRows.Prefix.Machine.Edge
