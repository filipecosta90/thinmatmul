import ThinMatmul.PackedRestrictionSlots

/-!
The auxiliary tensor is the product of the reserved residue copies
and column convolutions. Its leg maps insert one position and zero
every copy failing the local residue test. Agreement returns the
reader dots. Any compatible disagreement gives zero.
-/
namespace ThinMatmul.PackedRestriction
open Lean.Grind MultiTensor PackedHistory
attribute [local instance] Semiring.natCast
noncomputable section
open Classical
universe u
variable {K : Type u} [CommRing K] {d B : Nat} {l : List Batch} {L : Dimensions}

def auxiliary (K : Type u) [CommRing K] (B d : Nat) (l : List Batch) (L : Dimensions) :=
  (diag K (tags B l)).prod (grid K d (sizes B l) L)

def insertRow (B : Nat) (a : Fin 3) (h : History l) (u : Dot) (v : Tag l × Slot) : K :=
  mark B a (place B h a u) empty h v.1 * delta (place B h a u) v.2

def insert (B d : Nat) (L : Dimensions) (h : History l) :
    Maps (auxiliary K B d l L) (dots K d L) :=
  ⟨insertRow B 0 h,insertRow B 1 h,insertRow B 2 h⟩

def validDots (d : Nat) (L : Dimensions) (q : Triple Dot) := ∀ a, q a ∈ returning d L a

def auxValue (B d : Nat) (L : Dimensions) (x : Triple (History l)) (q : Triple Dot) : K :=
  (auxiliary K B d l L).form
    ((insert B d L (x 0)).left (q 0))
    ((insert B d L (x 1)).right (q 1))
    ((insert B d L (x 2)).out (q 2))

theorem inserted (hb : 4 ≤ B) (enough : Wide B l d)
    (x : Triple (History l)) (q : Triple Dot) (hq : validDots d L q) :
    let u := placed B x q
    auxValue B d L x q = tagSum B (same empty) x u *
      (grid K d (sizes B l) L).coeff (u 0) (u 1) (u 2) := by
  let u := placed B x q
  let f := fun a => mark (K:=K) B a (u a) empty (x a)
  have hm : ∀ a, u a ∈ positions d (sizes B l) L a :=
    fun a => place_mem hb enough _ _ _ (hq a)
  let T := grid K d (sizes B l) L
  have e := Tensor.form_prod (diag K (tags B l)) T (f 0) (f 1) (f 2)
    (delta (I:=Slot) (u 0)) (delta (I:=Slot) (u 1)) (delta (I:=Slot) (u 2))
  refine e.trans ?_
  rw [diag_form _ (tags_nd B l)]
  exact congrArg (tagSum B (same empty) x u * ·) (@Tensor.one_entry K _ (grid K d (sizes B l) L)
    (inferInstanceAs (DecidableEq Slot))
    (inferInstanceAs (DecidableEq Slot)) (inferInstanceAs (DecidableEq Slot)) (grid_nd K d (sizes B l) L)
    _ (hm 0) _ (hm 1) _ (hm 2))

theorem aligned_compat (x : Triple (History l)) (h : Aligned x) :
    Compatible (x 0) (x 1) (x 2) := by
  rw [same_iff.mp h]
  generalize x 0 = a
  clear h x
  induction l with
  | nil => trivial
  | cons w l ih =>
    obtain ⟨r,x⟩ := a
    have e := legs_ext (same r)
    exact ⟨by change Readers r r r; unfold Readers; change
              legs (same r 0) (same r 1) (same r 2) _ = _
              rw [e], fun _ _ => ih x⟩

variable {R : Type} [DecidableEq R]

theorem filtered (hb : 4 ≤ B) (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B)
    (P : Policy R l) (x : Triple (History l)) (q : Triple Dot) (hq : validDots d L q)
    (h : Compatible (x 0) (x 1) (x 2)) :
    let u := placed B x q
    auxValue B d L x q = (copies B P empty (ys q) x : K) *
      (grid K d (sizes B l) L).coeff (u 0) (u 1) (u 2) := by
  dsimp only
  rw [inserted hb enough x q hq]
  by_cases e : Hit (placed B x q)
  · have room : fits B l := fun b h => Nat.le_trans (width_spec hb b).1 (small b h)
    have eq := check (K:=K) hb room P empty x (ys q) h
    have slots_eq := unpack (placed B x q)
    rw [show third (placed B x q) = _ from e,placed_first,placed_second] at slots_eq
    dsimp only at eq
    rw [slots_eq] at eq
    rw [eq]
  · rw [grid_coeff,ite_eq_right e,Semiring.mul_zero,Semiring.mul_zero]

theorem aux_separation (hb : 4 ≤ B) (enough : Wide B l d) (small : ∀ b ∈ l, b.s ≤ B)
    (P : Policy R l) (x : Triple (History l)) (q : Triple Dot) (hq : validDots d L q)
    (h : Compatible (x 0) (x 1) (x 2)) :
    auxValue B d L x q = if Aligned x then
      (dots K d L).coeff (q 0) (q 1) (q 2) else 0 := by
  have hy : ∀ a i, 0 ≤ ys q a i ∧ ys q a i < ys q a i + 1 := by
    intro a i
    have m := box_spec.mp (member (hq (a+1))).1
    have e : 0 ≤ (q (a+1)).1 i := by
      by_cases e : i < d
      · exact (m.1 i e).1
      · rw [m.2 i (by omega)]; omega
    exact ⟨e, by omega⟩
  have t := (packed_histories hb small P (ys q) (fun a i => ys q a i + 1) hy).2.2.2 x
  rw [filtered hb enough small P x q hq h]
  split
  · rename_i e
    rw [(t.1 e).1, Semiring.natCast_one,Semiring.one_mul,grid_diagonal B d _ L x q e]
  · rename_i e
    rw [t.2 e,Semiring.natCast_zero,Semiring.zero_mul]

end
end ThinMatmul.PackedRestriction
