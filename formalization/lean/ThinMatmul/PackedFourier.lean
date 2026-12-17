import ThinMatmul.PackedRestriction
import ThinMatmul.FourierProduct

/-! Fourier convolution in the auxiliary tensor for a packed group.
A principal root and the inverse of each column length suffice over
a commutative ring. No distinct-point interpolation is needed. -/
namespace ThinMatmul.PackedFourier
open Lean.Grind MultiTensor PackedRestriction
open ScanCircuit (sumOn)
open PackedHistory (Batch Policy all)
attribute [local instance] Semiring.natCast
universe u
variable {K : Type u} [CommRing K] {n d B : Nat} {ζ c : K}

/-- Column (x,j) of the forward transform. -/
def forward (ζ : K) (x : Nat) (j : Fin n) := ζ^(j.val*x)

/-- The inverse transform, extended by zero for unused output rows. -/
def backward (ζ c : K) (z : Nat) (j : Fin n) :=
  if hz : z < n then c * Fourier.entry ζ (Fourier.J ⟨z,hz⟩) j else 0

theorem monomial (h : Fourier.Principal n ζ) (unit : c*(n:K) = 1)
    (x y z : Nat) (room : x+y < n) :
    sumOn (List.finRange n) (fun j => forward ζ x j * forward ζ y j * backward ζ c z j) =
      if x+y = z then 1 else 0 := by
  by_cases hz : z < n
  · let i : Fin n := ⟨z,hz⟩
    let k : Fin n := ⟨x+y,room⟩
    have eq := Fourier.square_entry h (Fourier.J i) k
    rw [Fourier.J_J] at eq
    refine Eq.trans ?_ (congrArg (c * ·) eq |>.trans ?_)
    · change _ = c * sumOn (List.finRange n)
        (fun j => Fourier.entry ζ (Fourier.J i) j * Fourier.entry ζ j k)
      rw [mul_sum]
      apply congr_sum
      intro j _
      rw [backward,dite_eq_left hz,forward,forward,← Semiring.pow_add,← Nat.mul_add]
      change Fourier.entry ζ j k * (c * Fourier.entry ζ (Fourier.J i) j) = _
      grind
    · simp only [show i = k ↔ x+y = z from ⟨fun e => congrArg Fin.val e.symm,
          fun e => Fin.ext e.symm⟩]
      split <;> simp [unit,Semiring.mul_zero]
  · simp [backward,hz,show x+y ≠ z by omega,Semiring.mul_zero,ScanCircuit.sumOn_zero]

structure Table (K : Type u) [CommRing K] (P : Dimensions) (d : Nat) where
  root : Fin 3 → Nat → K
  inv : Fin 3 → Nat → K
  principal : ∀ a i, i < d → Fourier.Principal (P a i) (root a i)
  unit : ∀ a i, i < d → inv a i * (P a i : K) = 1

variable {A L P : Dimensions}
namespace Table
variable (q : Table K P d)

def read (a : Fin 3) (x : Row) : {m : Nat} → Eval (P a) m → K
  | 0, _ => 1
  | m+1, (t,j) => read a x t * forward (q.root a m) (x m).toNat j

def recover (a : Fin 3) (z : Row) : {m : Nat} → Eval (P a) m → K
  | 0, _ => 1
  | m+1, (t,j) => recover a z t * backward (q.root a m) (q.inv a m) (z m).toNat j

def term (a : Fin 3) (x y z : Row) {m : Nat} (w : Eval (P a) m) :=
  q.read a x w * q.read a y w * q.recover a z w

open Classical in
theorem columns (a : Fin 3) (x y z : Row) (m : Nat) (le : m ≤ d)
    (room : ∀ i < m, (x i).toNat + (y i).toNat < P a i) :
    sumOn (points (P a) m) (q.term a x y z) =
      if ColumnsMatch x y z m then 1 else 0 := by
  induction m with
  | zero =>
    rw [ite_eq_left (show ColumnsMatch x y z 0 from fun _ h => (Nat.not_lt_zero _ h).elim)]
    change (1:K)*1*1 + 0 = 1
    grind
  | succ m ih =>
    have active : m < d := by omega
    let f := fun j : Fin (P a m) =>
      forward (q.root a m) (x m).toNat j * forward (q.root a m) (y m).toNat j *
        backward (q.root a m) (q.inv a m) (z m).toNat j
    have split := separate (points (P a) m) (List.finRange (P a m)) (q.term a x y z) f
    have h := monomial (q.principal _ _ active) (q.unit _ _ active)
      _ _ (z m).toNat (room m (by omega))
    have tail := ih (by omega) (fun i hi => room i (by omega))
    have eq : ColumnsMatch x y z (m+1) ↔
        ColumnsMatch x y z m ∧ (x m).toNat + (y m).toNat = (z m).toNat := by
      constructor
      · exact fun c => ⟨fun i hi => c i (by omega),c m (by omega)⟩
      · intro c i hi
        by_cases same : i = m
        · subst i; exact c.2
        · exact c.1 i (by omega)
    refine Eq.trans ?_ (split.trans ?_)
    · apply congr_sum
      rintro ⟨t,j⟩ _
      simp only [term,read,recover,f]
      grind
    · unfold f
      rw [h,tail]
      simp only [eq]
      split <;> split <;> simp_all only [and_true,and_false,↓reduceIte,
        Semiring.mul_one,Semiring.mul_zero]


open Classical
noncomputable section

theorem box_convolution (a : Fin 3) {x y z : Row}
    (room : ∀ i < d, plus A L a i ≤ P a i)
    (hx : x ∈ box (A a) d) (hy : y ∈ box (L a) d)
    (hz : z ∈ box (plus A L a) d) :
    sumOn (points (P a) d) (q.term a x y z) =
      if z = (fun i => x i + y i) then 1 else 0 := by
  have wide : ∀ i < d, (x i).toNat + (y i).toNat < P a i := by
    intro i hi
    have := (box_spec.mp hx).1 i hi
    have := (box_spec.mp hy).1 i hi
    have e := room i hi
    unfold plus at e
    omega
  rw [q.columns a _ _ _ d (Nat.le_refl _) wide]
  simp only [full_match hx hy hz]

def atX (u : Slot) (t : Wire P d) :=
  q.read 0 u.1 t.1 * q.read 2 u.2.1 t.2.2 * q.recover 1 u.2.2 t.2.1

def atY (u : Slot) (t : Wire P d) :=
  q.read 1 u.1 t.2.1 * q.read 0 u.2.1 t.1 * q.recover 2 u.2.2 t.2.2

def atZ (u : Slot) (t : Wire P d) :=
  q.read 2 u.1 t.2.2 * q.read 1 u.2.1 t.2.1 * q.recover 0 u.2.2 t.1

def gridMaps (A L : Dimensions) :
    Maps (diag K (wires P d)) (grid K d A L) := ⟨atX q,atY q,atZ q⟩

theorem split_forms (s : PackedHistory.Triple Slot) :
    sumOn (wires P d) (fun t => atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t) =
      three (fun a => sumOn (points (P a) d)
        (q.term a (first s a) (second s a) (third s a))) := by
  unfold three wires
  rw [Semiring.mul_assoc, ← separate, ← separate]
  apply congr_sum
  intro t _
  change atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t =
    q.term 0 (s 0).1 (s 1).2.1 (s 2).2.2 t.1 *
      (q.term 1 (s 1).1 (s 2).2.1 (s 0).2.2 t.2.1 *
       q.term 2 (s 2).1 (s 0).2.1 (s 1).2.2 t.2.2)
  unfold atX atY atZ term
  grind

theorem grid_product (u : PackedHistory.Triple Slot) :
    three (fun a => if third u a = (fun i => first u a i + second u a i)
      then (1:K) else 0) = if Hit u then 1 else 0 := by
  let eq := fun a => third u a = (fun i => first u a i + second u a i)
  have hit : Hit u ↔ eq 0 ∧ eq 1 ∧ eq 2 := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
    · rintro ⟨a,b,c⟩
      unfold Hit
      funext i
      have z : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases z with rfl|rfl|rfl
      · exact a
      · exact b
      · exact c
  change three (fun a => if eq a then (1:K) else 0) = _
  rw [three]
  by_cases a : eq 0 <;> by_cases b : eq 1 <;> by_cases c : eq 2 <;>
    simp [hit,a,b,c,Semiring.mul_one,Semiring.mul_zero]

theorem all_grid_forms
    (room : ∀ a i, i < d → plus A L a i ≤ P a i)
    (s : PackedHistory.Triple Slot) (hs : ∀ a, s a ∈ positions d A L a) :
    sumOn (wires P d) (fun t => atX q (s 0) t * atY q (s 1) t * atZ q (s 2) t) =
      (grid K d A L).coeff (s 0) (s 1) (s 2) := by
  rw [split_forms,grid_coeff, ← grid_product]
  apply congrArg three
  funext a
  have hx := (member (hs a)).1
  have hy := (member (member (hs (a+1))).2).1
  have hz := (member (member (hs (a+2))).2).2
  rw [plus12] at hy
  rw [plus21] at hz
  exact q.box_convolution (A := A) (L := L) a (room a) hx hy hz

def gridRank (A L : Dimensions)
    (room : ∀ a i, i < d → plus A L a i ≤ P a i) : Rank (grid K d A L) where
  Wire := Wire P d
  eq := inferInstance
  wires := wires P d
  distinct := wires_nd P d
  formula := ⟨q.gridMaps A L,by
    intro a ha b hb c hc
    refine (diag_form _ (wires_nd P d) (atX q a) (atY q b) (atZ q c)).trans ?_
    apply all_grid_forms q room (legs a b c)
    intro i
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc⟩

end
end Table

open Classical
noncomputable section
variable {l : List Batch} {T C : Tensor K} {R : Type} [DecidableEq R]
def auxRank (B d : Nat) (l : List Batch) (L P : Dimensions) (q : Table K P d)
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    Rank (auxiliary K B d l L) :=
  (Rank.direct (tags B l) (tags_nd B l)).prod
    (q.gridRank (sizes B l) L room)

theorem aux_terms (B d : Nat) (l : List Batch) (L P : Dimensions) (q : Table K P d)
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    (auxRank B d l L P q room).terms = budget B d l P := by
  exact (Rank.terms_prod (Rank.direct (tags B l) (tags_nd B l))
    (q.gridRank (sizes B l) L room)).trans
      (show (tags B l).length * (wires P d).length = budget B d l P by
        rw [tags_length,wire_count]; rfl)

/-- A diagonal entry tensor with exactly the prescribed budget suffices
for the convolution and residue part of the group. -/
theorem group (G : Tree l T C) (policy : Policy R l) (hb : 4 ≤ B)
    (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B) (L P : Dimensions)
    (nd : T.Distinct) (q : Table K P d)
    (room : ∀ a i, i < d → plus (sizes B l) L a i ≤ P a i) :
    let r := auxRank B d l L P q room
    r.terms = budget B d l P ∧ (all l).length = (l.map Batch.M).prod ∧
    Nonempty (Restriction (T.prod (@diag K _ r.Wire r.eq r.wires))
      ((diag K (all l)).prod (C.prod (dots K d L)))) :=
  ⟨aux_terms ..,PackedHistory.all_length l,⟨G.byRank policy hb enough small L nd _⟩⟩

end
end ThinMatmul.PackedFourier
