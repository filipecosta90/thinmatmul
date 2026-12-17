import IntegralPackedChain
import IntegralHeight
import ThinMatmul.SparsePorts

/-!
# Initial transforms of the two vector legs

Before the diagonal multiplication, each wire carries a copy, three
incident dot indices and one Fourier point per root. On the two vector
legs we may transform one root at a time. Each row has at most the
reserved transform length plus one inputs, and every coefficient is
an integral monomial or zero.
-/
namespace ThinMatmul.IntegralAlgebra.RootSteps
open MultiState (Config Shape Leg)
open IntegralLayers (Factor Coeff raw cleared)
open PackedFourier (Transform)
open Interpolate (prod)
open Panel (total through_total total_congr)
open SmoothOrders (orders)
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m C s : ℕ} {hm : 0 < m} {T : Type}

abbrev Slot (T : Type) (s C : ℕ) := T × (Fin s → Fin C)
abbrev Matrix (m C : ℕ) := Fin C → Fin C → E m

def numeral (G : Config s) (C : ℕ) :
    Slot G.Point s C ≃ Fin (G.copies * (G.xy * (G.yz * G.zx)) * C^s) :=
  let e₁ : Fin G.yz × Fin G.zx ≃ Fin (G.yz * G.zx) := finProdFinEquiv
  let e₂ := (Equiv.prodCongr (Equiv.refl (Fin G.xy)) e₁).trans finProdFinEquiv
  let e₃ := (Equiv.prodCongr (Equiv.refl (Fin G.copies)) e₂).trans finProdFinEquiv
  (Equiv.prodCongr e₃ finFunctionFinEquiv).trans finProdFinEquiv

def slots (G : Config s) (C : ℕ) : Schedule (Slot G.Point s C) where
  entries := (List.finRange _).map (numeral G C).symm
  covers z := List.mem_map.mpr ⟨_,List.mem_finRange _,(numeral G C).symm_apply_apply z⟩

theorem slots_nd (G : Config s) (C : ℕ) : (slots G C).entries.Nodup :=
  (List.nodup_finRange _).map (numeral G C).symm.injective

theorem slots_size (G : Config s) (C : ℕ) :
    (slots G C).size = G.copies * G.xy * G.yz * G.zx * C^s := by
  simp [slots,Schedule.size,mul_assoc]

def step (hm : 0 < m) (T : Type) (A : Matrix m C) (i : Fin s) :
    Factor (extension hm).h (m : E m) (Slot T s C) C where
  exponent := 0
  rows x := {
    main := (x,Coeff.integral _ _ _ 0)
    extra := (List.finRange C).map fun k =>
      ((x.1,Function.update x.2 i k),Coeff.integral _ _ _ (A (x.2 i) k))
    fit := by simp }

def program (hm : 0 < m) (T : Type) (A : Matrix m C) (l : List (Fin s)) :=
  l.reverse.map (step hm T A)

theorem depth (hm : 0 < m) (T : Type) (A : Matrix m C) (s : ℕ) :
    (program hm T A (List.finRange s)).length = s := by simp [program]

theorem integral (hm : 0 < m) (T : Type) (A : Matrix m C) (l : List (Fin s)) :
    IntegralLayers.exponent (program hm T A l) = 0 := by
  simp [IntegralLayers.exponent,program,Function.comp_def,step]

theorem edges (hm : 0 < m) (T : Type) (A : Matrix m C) (l : List (Fin s))
    (h : ∀ a b, Height (orders m) (A a b) 1) :
    ∀ f ∈ cleared (program hm T A l), EdgeBits m 0 f := by
  intro f hf x e he
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  rcases List.mem_cons.mp he with rfl | he
  · simp only [Factor.cleared,step,Coeff.integral,IntegralLayers.coeffs,Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.one_mul]
    exact Height.zero _ _
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hu
    simp only [Coeff.integral,Lean.Grind.Semiring.pow_zero,Lean.Grind.Semiring.one_mul]
    exact h _ _

theorem apply_step (hm : 0 < m) (A : Matrix m C) (i : Fin s)
    (v : Slot T s C → K hm) (u : Slot T s C) :
    Layer.applyStep (step hm T A i).raw v u =
      total (List.finRange C) fun k =>
        (extension hm).h.map (A (u.2 i) k) * v (u.1,Function.update u.2 i k) := by
  simp only [Layer.applyStep,Layer.Row.eval,Layer.Row.read,Factor.raw,IntegralLayers.coeffs,step,
    Coeff.integral,(extension hm).h.zero,Lean.Grind.Semiring.zero_mul,
    GradedExpansion.Plan.sumOn,total,List.map_map]
  rw [Lean.Grind.Semiring.add_comm,Lean.Grind.Semiring.add_zero]
  rfl

private theorem focus {R : Type} [Lean.Grind.CommRing R] (f : Fin s → R) (i : Fin s) :
    prod f = f i * prod (fun k => if k = i then 1 else f k) := by
  induction s with
  | zero => exact Fin.elim0 i
  | succ s ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [prod,List.ofFn_succ,Lean.Grind.Semiring.one_mul]
    · have eq := ih (fun k => f k.succ) j
      simp only [prod,List.ofFn_succ,List.prod_cons,Ne.symm (Fin.succ_ne_zero j),
        Fin.succ_inj,ite_false] at *
      rw [eq,← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm (f 0),
        Lean.Grind.Semiring.mul_assoc]

def kernel (hm : 0 < m) (A : Matrix m C) (l : List (Fin s))
    (a x : Fin s → Fin C) : K hm :=
  prod fun i => if i ∈ l then (extension hm).h.map (A (x i) (a i)) else
    if a i = x i then 1 else 0

private theorem kernel_step (hm : 0 < m) (A : Matrix m C) (i : Fin s)
    (l : List (Fin s)) (hi : i ∉ l) (a x : Fin s → Fin C) (k : Fin C) :
    (extension hm).h.map (A (x i) k) * kernel hm A l a (Function.update x i k) =
      if a i = k then kernel hm A (i::l) a x else 0 := by
  unfold kernel
  rw [focus _ i,focus (fun j => if j ∈ i::l then _ else _) i]
  simp only [List.mem_cons_self,ite_true,hi,ite_false,Function.update_self]
  by_cases h : a i = k
  · simp only [h,ite_true,Lean.Grind.Semiring.one_mul]
    apply congrArg (_ * ·)
    apply congrArg prod
    funext j
    by_cases e : j = i
    · simp [e]
    · simp [e,Function.update_of_ne]
  · simp [h,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]

theorem apply_program {U : Type} (hm : 0 < m) (A : Matrix m C) (a : U → Fin s → Fin C)
    (v : T → U → K hm) (xs : List U) (l : List (Fin s)) (nd : l.Nodup) (u : Slot T s C) :
    Layer.run (raw (program hm T A l))
      (fun z => total xs fun x => v z.1 x * (if a x = z.2 then 1 else 0)) u =
      total xs fun x => v u.1 x * kernel hm A l (a x) u.2 := by
  induction l generalizing u with
  | nil =>
    have kernel_nil (x : U) : kernel hm A [] (a x) u.2 = if a x = u.2 then 1 else 0 := by
      simp only [kernel,List.not_mem_nil,ite_false]
      exact Interpolate.prod_delta _ _
    simp only [kernel_nil]
    rfl
  | cons i l ih =>
    obtain ⟨hi,nd⟩ := List.nodup_cons.mp nd
    have steps : raw (program hm T A (i::l)) =
        raw (program hm T A l) ++ [(step hm T A i).raw] := by
      simp [raw,program]
    rw [steps,Layer.run_append]
    change Layer.applyStep (step hm T A i).raw _ u = _
    rw [apply_step]
    simp only [ih nd,← BatchRestriction.pull]
    rw [Panel.exchange]
    apply total_congr
    intro x _
    refine Eq.trans ?_ (BatchRestriction.select _ (List.nodup_finRange C) (a x i)
      (List.mem_finRange _) (fun _ => v u.1 x * kernel hm A (i::l) (a x) u.2))
    apply total_congr
    intro k _
    rw [← Lean.Grind.Semiring.mul_assoc,Lean.Grind.CommSemiring.mul_comm _ (v u.1 x),
      Lean.Grind.Semiring.mul_assoc,kernel_step _ _ _ _ hi]
    split <;> simp [Lean.Grind.Semiring.mul_zero]

def combined : List (Part m) → E m
  | [] => 1
  | p::l => root p * combined l

theorem combined_eq (hm : 0 < m) (l : List (Part m)) :
    (extension hm).h.map (combined l) = Fourier.root (l.map (digit hm)) := by
  induction l with
  | nil => exact (extension hm).h.one
  | cons p l ih =>
    rw [combined,(extension hm).h.mul,ih]
    rfl

theorem combined_monomial (l : List (Part m)) : Monomial (orders m) (combined l) := by
  induction l with
  | nil => exact one _
  | cons p l ih => exact (root_monomial p).mul ih

def forward (C w : ℕ) (a : E m) : Matrix m C :=
  fun j i => if j.val < w then a^(j.val*i.val) else 0

theorem forward_height (C w : ℕ) (l : List (Part m)) (j i : Fin C) :
    Height (orders m) (forward C w (combined l) j i) 1 := by
  unfold forward
  split
  · exact ((combined_monomial _).pow _).height
  · exact Height.zero _ _

def view (x : Fin s → Fin C) : Fin s → ℕ := fun i => (x i).val
def bound (pos : 0 < C) (x : Fin s → ℕ) : Fin s → Fin C :=
  fun i => ⟨x i % C,Nat.mod_lt _ pos⟩

theorem view_bound (pos : 0 < C) (x : Fin s → ℕ) (fit : ∀ i, x i < C) :
    view (bound pos x) = x := funext fun i => Nat.mod_eq_of_lt (fit i)

theorem bound_view (pos : 0 < C) (x : Fin s → Fin C) :
    bound pos (view x) = x := funext fun i => Fin.ext (Nat.mod_eq_of_lt (x i).isLt)

def load {U : Type} [DecidableEq U] (xs : List U) (pick : T → (Fin s → ℕ) → U)
    (v : U → K hm) (u : Slot T s C) : K hm :=
  if pick u.1 (view u.2) ∈ xs then v (pick u.1 (view u.2)) else 0

theorem select_load {U : Type} [DecidableEq U] (xs : List U) (nd : xs.Nodup)
    (pick : T → (Fin s → ℕ) → U) (hit : T → U → Prop) [∀ t u, Decidable (hit t u)]
    (coord : U → Fin s → ℕ) (pos : 0 < C)
    (match_coord : ∀ t x y, pick t y = x ↔ hit t x ∧ coord x = y)
    (fit : ∀ x ∈ xs, ∀ i, coord x i < C) (v : U → K hm) (u : Slot T s C) :
    load xs pick v u = total xs (fun x =>
      (if hit u.1 x then v x else 0) * (if bound pos (coord x) = u.2 then 1 else 0)) := by
  rw [load,← Panel.total_delta xs nd]
  apply total_congr
  intro x hx
  have e : bound pos (coord x) = u.2 ↔ coord x = view u.2 := by
    constructor
    · intro eq
      rw [← eq,view_bound pos _ (fit x hx)]
    · intro eq
      rw [eq,bound_view]
  simp only [e]
  by_cases h : pick u.1 (view u.2) = x
  · subst x
    obtain ⟨h₁,h₂⟩ := (match_coord u.1 _ (view u.2)).mp rfl
    simp only [h₁,h₂,ite_true,Lean.Grind.Semiring.mul_one]
  · rw [ite_eq_right h]
    by_cases a : hit u.1 x
    · have b := fun eq => h ((match_coord _ _ _).mpr ⟨a,eq⟩)
      rw [ite_eq_right b,Lean.Grind.Semiring.mul_zero]
    · rw [ite_eq_right a,Lean.Grind.Semiring.zero_mul]

theorem apply_transform {U : Type} [DecidableEq U] (hm : 0 < m) (A : Matrix m C)
    (xs : List U) (nd : xs.Nodup)
    (pick : T → (Fin s → ℕ) → U) (hit : T → U → Prop) [∀ t u, Decidable (hit t u)]
    (coord : U → Fin s → ℕ) (pos : 0 < C)
    (match_coord : ∀ t x y, pick t y = x ↔ hit t x ∧ coord x = y)
    (fit : ∀ x ∈ xs, ∀ i, coord x i < C) (v : U → K hm) (u : Slot T s C) :
    Layer.run (raw (program hm T A (List.finRange s))) (load xs pick v) u =
      total xs (fun x => v x * if hit u.1 x then
        prod (fun i => (extension hm).h.map (A (u.2 i) (bound pos (coord x) i))) else 0) := by
  rw [funext (select_load xs nd pick hit coord pos match_coord fit v)]
  rw [apply_program hm A (fun x => bound pos (coord x))
    (fun a x => if hit a x then v x else 0) xs _ (List.nodup_finRange _)]
  apply total_congr
  intro x _
  simp only [kernel,List.mem_finRange,ite_true]
  split <;> simp [Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]

variable (G : Config s) (q : Transform (K hm) C)

def wire (u : Slot G.Point s C) : G.Wire := (u.1,view u.2)

def port (pos : 0 < C) (x : G.Wire) : Slot G.Point s C := (x.1,bound pos x.2)

theorem wire_port (pos : 0 < C) (x : G.Wire) (hx : x ∈ G.wires (fun _ => C)) :
    wire G (port G pos x) = x := by
  rw [wire,port,view_bound pos x.2 ((BatchRestriction.axes_mem _ _).mp (MultiTensor.member hx).2)]

def pickY (t : G.Point) (x : Fin s → ℕ) : G.Y := (t.1,t.2.2.1,t.2.1,x)
def pickZ (t : G.Point) (x : Fin s → ℕ) : G.Z := (t.1,t.2.2.2,t.2.2.1,x)

abbrev ys := MultiState.schedule G.copies G.yz G.xy (Shape.y ∘ G.factors)
abbrev zs := MultiState.schedule G.copies G.zx G.yz (Shape.z ∘ G.factors)

def vector (hm : 0 < m) (C w : ℕ) (l : List (Part m)) :
    StepList hm (Slot G.Point s C) C :=
  program hm G.Point (forward C w (combined l)) (List.finRange s)

private theorem linear (l : List (Part m)) (root : q.root = Fourier.root (l.map (digit hm)))
    (side : Leg) (external : ∀ i, side ≠ (G.factors i).output)
    (pos : 0 < C) (u : Slot G.Point s C) (x : Fin s → ℕ) (hx : ∀ i, x i < C) :
    prod (fun i => (extension hm).h.map
      (forward C q.n (combined l) (u.2 i) (bound pos x i))) =
      PackedFourier.linear G (fun _ => q) side x (wire G u).2 := by
  apply congrArg prod
  funext i
  have e : (bound pos x i).val = x i := Nat.mod_eq_of_lt (hx i)
  simp only [PackedFourier.Transform.weight,external,ite_false,wire,view,forward,e]
  split
  · rw [IntegralLayers.map_pow,combined_eq,root]
    rfl
  · exact (extension hm).h.zero

theorem right (l : List (Part m)) (root : q.root = Fourier.root (l.map (digit hm)))
    (outside : ∀ i, Leg.y ≠ (G.factors i).output)
    (pos : 0 < C) (small : ∀ i, (G.factors i).y ≤ C) (v : G.Y → K hm)
    (u : Slot G.Point s C) :
    Layer.run (raw (vector G hm C q.n l)) (load (ys G) (pickY G) v) u =
      total (ys G) (fun y => v y * PackedFourier.right G (fun _ => q) y (wire G u)) := by
  let hit := fun (t : G.Point) (y : G.Y) =>
    y.1 = t.1 ∧ y.2.1 = t.2.2.1 ∧ y.2.2.1 = t.2.1
  have fit : ∀ y ∈ ys G, ∀ i, y.2.2.2 i < C := fun y hy i =>
    ((MultiState.scheduled.mp hy) i).trans_le (small i)
  rw [vector,apply_transform hm _ _ (MultiState.schedule_nd ..) _ hit
    (fun y => y.2.2.2) pos (by simp [hit,pickY,Prod.ext_iff,eq_comm,and_assoc]) fit]
  apply total_congr
  intro y hy
  rw [linear G q l root .y outside pos _ _ (fit y hy)]
  rfl

theorem out (l : List (Part m)) (root : q.root = Fourier.root (l.map (digit hm)))
    (outside : ∀ i, Leg.z ≠ (G.factors i).output)
    (pos : 0 < C) (small : ∀ i, (G.factors i).z ≤ C) (v : G.Z → K hm)
    (u : Slot G.Point s C) :
    Layer.run (raw (vector G hm C q.n l)) (load (zs G) (pickZ G) v) u =
      total (zs G) (fun z => v z * PackedFourier.out G (fun _ => q) z (wire G u)) := by
  let hit := fun (t : G.Point) (z : G.Z) =>
    z.1 = t.1 ∧ z.2.1 = t.2.2.2 ∧ z.2.2.1 = t.2.2.1
  have fit : ∀ z ∈ zs G, ∀ i, z.2.2.2 i < C := fun z hz i =>
    ((MultiState.scheduled.mp hz) i).trans_le (small i)
  rw [vector,apply_transform hm _ _ (MultiState.schedule_nd ..) _ hit
    (fun z => z.2.2.2) pos (by simp [hit,pickZ,Prod.ext_iff,eq_comm,and_assoc]) fit]
  apply total_congr
  intro z hz
  rw [linear G q l root .z outside pos _ _ (fit z hz)]
  rfl

private theorem rebracket {U V : Type} {R : Type} [Lean.Grind.CommRing R]
    (xs : List U) (ys : List V) (a : V → R) (b : V → U → R) (c : U → R) :
    total xs (fun x => total ys (fun y => a y * b y x) * c x) =
      total ys (fun y => a y * total xs (fun x => b y x * c x)) := by
  simp only [← BatchRestriction.pull]
  rw [Panel.exchange]
  apply total_congr
  intro x _
  rw [through_total _ _ (fun u => u*c x) (fun p q => Lean.Grind.Semiring.right_distrib p q _)]
  apply total_congr
  intro y _
  exact Lean.Grind.Semiring.mul_assoc _ _ _

open MultiTensor (Tensor Restriction Rank)
open PackedFourier (initial)
variable {B D : Tensor (K hm)} (l : List (Part m))
  (large : ∀ i, (G.factors i).need ≤ q.n)
  (f : Restriction (G.tensor (K hm)) B) (g : Restriction B D)

def source (large : ∀ i, (G.factors i).need ≤ q.n)
    (f : Restriction (G.tensor (K hm)) B) (g : Restriction B D) : Rank D :=
  ((initial G (fun _ => q) large).restrict f).restrict g

def ports (pos : 0 < C) (j : Fin (G.wires (fun _ => C)).length) :=
  port G pos ((G.wires (fun _ => C)).get j)

theorem source_right (root : q.root = Fourier.root (l.map (digit hm)))
    (outside : ∀ i, Leg.y ≠ (G.factors i).output)
    (pos : 0 < C) (small : ∀ i, (G.factors i).y ≤ C)
    (x : D.Y) (j : Fin (source G q large f g).terms) :
    Layer.run (raw (vector G hm C q.n l)) (load (ys G) (pickY G) ((f.thenDo g).maps.right x))
      (ports G pos j) =
      (source G q large f g).formula.maps.right x ((source G q large f g).wires.get j) := by
  erw [right G q l root outside pos small,ports,wire_port G pos _ (List.get_mem _ _)]
  exact rebracket (ys G) B.ys (g.maps.right x) f.maps.right
    (fun y => PackedFourier.right G (fun _ => q) y ((G.wires (fun _ => C)).get j))

theorem source_out (root : q.root = Fourier.root (l.map (digit hm)))
    (outside : ∀ i, Leg.z ≠ (G.factors i).output)
    (pos : 0 < C) (small : ∀ i, (G.factors i).z ≤ C)
    (x : D.Z) (j : Fin (source G q large f g).terms) :
    Layer.run (raw (vector G hm C q.n l)) (load (zs G) (pickZ G) ((f.thenDo g).maps.out x))
      (ports G pos j) =
      (source G q large f g).formula.maps.out x ((source G q large f g).wires.get j) := by
  erw [out G q l root outside pos small,ports,wire_port G pos _ (List.get_mem _ _)]
  exact rebracket (zs G) B.zs (g.maps.out x) f.maps.out
    (fun z => PackedFourier.out G (fun _ => q) z ((G.wires (fun _ => C)).get j))

theorem cost (hm : 0 < m) (w : ℕ) (l : List (Part m)) :
    Layer.Sparse.vectorCost (slots G C) C (vector G hm C w l).length =
      G.copies*G.xy*G.yz*G.zx*C^s * (3*(C+1)*s) := by
  rw [Layer.Sparse.vectorCost,slots_size,vector,depth]

end
end ThinMatmul.IntegralAlgebra.RootSteps

namespace ThinMatmul.IntegralAlgebra.Prepared
open RootSteps SmoothOrders PackedFourier
open PackedBranch (Shapes Dots config)
open SingleRun (Three)
open IntegralLayers (raw cleared)
open MultiTensor (Restriction)
noncomputable section

variable {n d M m p H I x y k : ℕ} {a : Three n d M}
  {ts : List Ticket} {F G : Shapes (2*d)} {w : needed n a.lists → ℕ}
  (b : Prepared n d M a ts F G) (R : Reserved n H (lengthAt n a.lists) p m w)
  (A : ℕ) (V : Dots)

abbrev cap (n : ℕ) := reservation n (2^n)
theorem cap_pos (n : ℕ) : 0 < cap n := Nat.add_pos_left (Nat.two_pow_pos _) _

def parts : List (Part m) :=
  let h := cap_order R (t:=2^n) (.inl (by simp [needed]))
  shortParts R.1 (lt_of_lt_of_le (Nat.two_pow_pos _) h.1) h.2.2

theorem parts_eq : (rootTransform R).root = Fourier.root ((parts R).map (digit R.1)) := rfl

def play (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    Restriction ((config A V F).tensor (K R.1))
    ((config (SingleRun.run n A (trace ts)) (roll n V ts) G).tensor (K R.1)) :=
  b.path.play (by have := b.hn; omega)
    (fun _ h => (a.each (by have := b.hn; omega) b.hm b.hd b.hu (b.agrees ▸ h)).1)
    (fun l h => padded_group R l (b.agrees ▸ h)) A V reader

variable (copies : I ≤ SingleRun.run n A a.lists)
  (rows : x ≤ roll n V ts 1) (cols : y ≤ roll n V ts 2) (inner : k ≤ roll n V ts 0)

def crop : Restriction ((config (SingleRun.run n A (trace ts)) (roll n V ts) G).tensor (K R.1))
    (OuterBlocks.simultaneous (K R.1) I x y k) :=
  terminal _ (b.agrees.symm ▸ copies) rows cols inner b.live

def body (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :=
  (b.play R A V reader).thenDo (b.crop R A V copies rows cols inner)

def rootVector (F : Shapes (2*d)) : StepList R.1 (Slot (config A V F).Point (2*d) (cap n)) (cap n) :=
  vector (config A V F) R.1 (cap n) (rootTransform R).n (parts R)

theorem rootVector_cost (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    let G₀ := config A V F
    let L := rootVector R A V F
    let r := (b.rank R A V copies rows cols inner reader).terms
    (slots G₀ (cap n)).size = r ∧ L.length = 2*d ∧ IntegralLayers.exponent L = 0 ∧
    (∀ f ∈ cleared L, EdgeBits m 0 f) ∧
    2 * Layer.Sparse.vectorCost (slots G₀ (cap n)) (cap n) L.length ≤ r*2^(3*d) := by
  intro G₀ L r
  have nlo := b.hn
  have nd : n ≤ d := (Nat.le_mul_of_pos_right _ (Population.mesh_size (by omega : 257 ≤ n)).1).trans
    ((Nat.le_mul_of_pos_right _ (Population.ell_pos n)).trans b.hd)
  have rsize : G₀.copies*G₀.xy*G₀.yz*G₀.zx*(cap n)^(2*d) = r :=
    (b.rank_terms R A V copies rows cols inner reader).symm
  have depth : L.length = 2*d := RootSteps.depth _ _ _ _
  have slots_size : (slots G₀ (cap n)).size = r := (RootSteps.slots_size _ _).trans rsize
  refine ⟨slots_size,depth,integral _ _ _ _,edges _ _ _ _ (forward_height _ _ _),?_⟩
  rw [Layer.Sparse.vectorCost,depth,slots_size,Nat.mul_left_comm]
  apply Nat.mul_le_mul_left
  have hi : cap n+1 ≤ 2^(d+2) := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right nd 2))
    unfold cap reservation
    rw [pow_add]
    have := Nat.div_le_self (2^n) (n^20)
    have := Nat.two_pow_pos n
    omega
  have hd : d ≤ 2^d := (Nat.lt_two_pow_self).le
  calc
    _ ≤ 2*(3*2^(d+2)*(2*2^d)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ hd))
    _ = 12*2^(d+2+d) := by rw [pow_add _ (d+2)]; ring
    _ ≤ 2^4*2^(d+2+d) := Nat.mul_le_mul_right _ (by decide)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

include b in
private theorem big (i : Fin (2*d)) : (F i).need ≤ (rootTransform R).n :=
  (b.large i).trans (cap_order R (.inl (by simp [needed]))).1

theorem rootVector_right (outputs : ∀ i, (F i).output = .x)
    (small : ∀ i, (F i).y ≤ cap n)
    (i : GroupedRect.Combine.Block I y k) (j : Fin ((config A V F).wires (fun _ => cap n)).length)
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    let G₀ := config A V F
    let v := (b.body R A V copies rows cols inner reader).maps.right i
    Layer.run (raw (rootVector R A V F)) (load (ys G₀) (pickY G₀) v)
      (ports G₀ (cap_pos n) j) =
      (b.rank R A V copies rows cols inner reader).formula.maps.right i
        ((b.rank R A V copies rows cols inner reader).wires.get j) :=
  source_right (config A V F) (rootTransform R) (parts R) (b.big R)
    (b.play R A V reader) (b.crop R A V copies rows cols inner) (parts_eq R)
    (fun t => by change MultiState.Leg.y ≠ (F t).output; rw [outputs]; decide)
    (cap_pos n) small i j

theorem rootVector_out (outputs : ∀ i, (F i).output = .x)
    (small : ∀ i, (F i).z ≤ cap n)
    (i : GroupedRect.Combine.Block I x k) (j : Fin ((config A V F).wires (fun _ => cap n)).length)
    (reader : PackedBranch.Group.Reader (K R.1) := PackedBranch.Group.direct _) :
    let G₀ := config A V F
    let v := (b.body R A V copies rows cols inner reader).maps.out i
    Layer.run (raw (rootVector R A V F)) (load (zs G₀) (pickZ G₀) v)
      (ports G₀ (cap_pos n) j) =
      (b.rank R A V copies rows cols inner reader).formula.maps.out i
        ((b.rank R A V copies rows cols inner reader).wires.get j) :=
  source_out (config A V F) (rootTransform R) (parts R) (b.big R)
    (b.play R A V reader) (b.crop R A V copies rows cols inner) (parts_eq R)
    (fun t => by change MultiState.Leg.z ≠ (F t).output; rw [outputs]; decide)
    (cap_pos n) small i j

end
end ThinMatmul.IntegralAlgebra.Prepared
