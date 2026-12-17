import MarkBox
import SeedLabels
import LiveAssign
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace ThinMatmul.LiveChart
open ReaderResidue
variable {A X C : Type}

/-- List order is the reverse of execution order. Each new instruction is
the image of the next named point, paired with its destination. -/
def shuffle [DecidableEq X] : List (X × X) → Equiv.Perm X
  | [] => Equiv.refl X
  | (i,j)::l => (shuffle l).trans (Equiv.swap i j)

def script [DecidableEq X] (p q : A ↪ X) : List A → List (X × X)
  | [] => []
  | x::l =>
    let r := script p q l
    ((shuffle r) (p x),q x)::r

theorem script_length [DecidableEq X] (p q : A ↪ X) (a : List A) :
    (script p q a).length = a.length := by
  induction a <;> simp [script, *]

theorem shuffle_spec [DecidableEq X] (p q : A ↪ X) (c : X → C)
    (matchLabel : ∀ a, c (p a) = c (q a)) (l : List A) :
    let e := shuffle (script p q l)
    (∀ x, c (e x) = c x) ∧ ∀ a ∈ l, e (p a) = q a := by
  induction l with
  | nil => exact ⟨fun _ => rfl,by simp⟩
  | cons a l ih =>
    let e := shuffle (script p q l)
    obtain ⟨he,h⟩ := ih
    change (∀ x, c ((e.trans (Equiv.swap (e (p a)) (q a))) x) = c x) ∧
        ∀ b ∈ a::l, (e.trans (Equiv.swap (e (p a)) (q a))) (p b) = q b
    change ∀ x, c (e x) = c x at he
    constructor
    · intro x
      rw [Equiv.trans_apply, ← he x]
      by_cases h₁ : e x = e (p a)
      · rw [h₁, Equiv.swap_apply_left,he, matchLabel]
      by_cases h₂ : e x = q a
      · rw [h₂, Equiv.swap_apply_right,he,matchLabel]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · intro b hb
      rw [Equiv.trans_apply]
      by_cases eq : b = a
      · rw [eq,Equiv.swap_apply_left]
      have h₁ : e (p b) = q b := h b ((List.mem_cons.mp hb).resolve_left eq)
      rw [Equiv.swap_apply_of_ne_of_ne (fun u => eq (p.injective (e.injective u)))
        (fun u => eq (q.injective (h₁.symm.trans u))),h₁]

def fibre [DecidableEq X] [DecidableEq A] (sa : Schedule A) (l : A → X) (x : X) :=
  (sa.entries.filter fun i => decide (l i = x)).dedup

theorem fibre_mem [DecidableEq X] [DecidableEq A] (sa : Schedule A) (l : A → X) (a : A) :
    a ∈ fibre sa l (l a) := by simp [fibre,sa.covers]

theorem fibre_range [DecidableEq X] [DecidableEq A] {r : ℕ}
    (sa : Schedule A) (l : A → X) (h : ∃ g : A ↪ X × Fin r, ∀ a, (g a).1 = l a) (x : X) :
    (fibre sa l x).length ≤ r := by
  obtain ⟨g,hg⟩ := h
  let a := fibre sa l x
  have nd : a.Nodup := List.nodup_dedup _
  have inj : Set.InjOn (fun z => (g z).2) {z | z ∈ a} := by
    intro i hi j hj eq
    have one : ∀ z ∈ a, l z = x := fun _ hz => of_decide_eq_true
      (List.mem_filter.mp (List.mem_dedup.mp hz)).2
    exact g.injective (Prod.ext ((hg i).trans ((one i hi).trans
      ((one j hj).symm.trans (hg j).symm))) eq)
  have b := nd.map_on inj
  simpa using b.length_le_card

def index [DecidableEq X] [DecidableEq A] {r : ℕ} (sa : Schedule A) (l : A → X)
    (h : ∃ g : A ↪ X × Fin r, ∀ a, (g a).1 = l a) :
    {g : A ↪ X × Fin r // ∀ a, (g a).1 = l a} := by
  let put : A → X × Fin r := fun a => (l a,⟨(fibre sa l (l a)).idxOf a,
    (List.idxOf_lt_length_of_mem (fibre_mem sa l a)).trans_le (fibre_range sa l h _)⟩)
  refine ⟨⟨put,?_⟩,fun _ => rfl⟩
  intro i j e
  have eq : l i = l j := congrArg Prod.fst e
  have same : (fibre sa l (l i)).idxOf i = (fibre sa l (l j)).idxOf j :=
    congrArg (fun a => a.2.val) e
  have hi := fibre_mem sa l i
  rw [eq] at same hi
  exact (List.idxOf_inj hi).mp same
end ThinMatmul.LiveChart

/-! Executable alignment of one physical chart. For each fixed outside
label, number the live rows by their first occurrence in its fibre.
The remaining rows retain a bijective assignment by a finite sequence
of transpositions within each label class. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6400
namespace ThinMatmul.LiveChart
open PackedBranch
open IntegralAlgebra
open VectorBranch (On Selected)
open ChainRows.Prefix.Machine
open ReaderPolicy WindowPower
open LiveCap (Site)
open BlockVariance (Move Tuple)
open ReaderResidue (Digits Shape Iso)
attribute [local instance] Lean.Grind.Semiring.natCast
attribute [local csimp] box_eq Cut.join_eq Cut.joint_eq
variable {n d s I m : ℕ}
    {V : Dots} {jobs : List Job} {F G : Shapes s}
    {u : Site n d s jobs V} {ls : List ℕ}

def frame {X : Type} {l ms : List Move} {z P : ℕ} (D : Digits n m) (ps : List (Shape n))
    (e : Tuple l × Tuple (bundle D ps) ≃ Tuple ms)
    (size : z*cells ps = P) (f : Tuple ms × Fin P ≃ X) :
    Outside l z × Residues.Physical D.Labels ps ≃ X :=
  (((((Equiv.refl _).prodCongr (box D ps)).trans (Equiv.prodProdProdComm _ _ _ _)).trans
    (e.prodCongr (finProdFinEquiv.trans (finCongr size))))).trans f

def iso {X Y : Type} (f : X ≃ Y) : Iso X Y := ⟨f,f.symm,f.symm_apply_apply,f.apply_symm_apply⟩

namespace Cut
variable (t : Cut u F ls) {A : Type} {f : Layout u I F}

def localRows : Schedule t.Local :=
  let b := (BlockVariance.tuples (bundle (D u ls) t.ps)).pair (Schedule.fin (cells t.ps))
  let e := box (D u ls) t.ps
  ⟨b.entries.map e.symm, fun x => List.mem_map.mpr ⟨e x,b.covers _,e.symm_apply_apply x⟩⟩

def point : t.Local :=
  let b := BlockVariance.tuples (bundle (D u ls) t.ps)
  have e : 0 < cells t.ps := by
    rw [t.cell_count]
    exact Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by have := u.hn; omega)))
      (Nat.pow_pos (Nat.pow_pos (by decide)))
  (box _ _).symm (b.entries.get ⟨0,LiveCap.tuple_pos _⟩,⟨0,e⟩)

theorem assignmentSpace (B : t.Boundary f A) : ∃ g : A ↪ t.Other I, ∀ a, (g a).1 = B.outside a := by
  obtain ⟨a⟩ := t.assign B
  exact ⟨a.addr,a.label⟩

def arrange (B : t.Boundary f A) (sa : Schedule A) : t.Assignment B := by
  letI : DecidableEq (Tuple t.rest) := digitEq t.rest
  letI : DecidableEq A := fun a b => decidable_of_iff (B.put (a,t.point) = B.put (b,t.point))
    (by rw [B.put.injective.eq_iff,Prod.mk.injEq,and_iff_left rfl])
  let h := index sa B.outside (t.assignmentSpace B)
  let e := frame (D u ls) t.ps t.join (t.exact_size I) f
  let p : A × t.Local ↪ t.Other I × t.Local :=
    ⟨fun x => (h.val x.1,x.2),fun _ _ eq => Prod.ext (h.val.injective (congrArg Prod.fst eq))
      (congrArg (@Prod.snd (t.Other I) t.Local) eq)⟩
  let l := sa.pair t.localRows
  let cmds := script (p.trans e.toEmbedding) B.put l.entries
  let v := shuffle cmds
  have he (o : t.Other I) (i : t.Local) : (f.symm (e (o,i))).1 =
      t.join (o.1,(box (D u ls) t.ps i).1) :=
    prepare_label _ _ _ _ _ _ _
  have agree (i : A × t.Local) :
      (f.symm ((p.trans e.toEmbedding) i)).1 = (f.symm (B.put i)).1 := by
    obtain ⟨a,x⟩ := i
    change (f.symm (e (h.val a,x))).1 = _
    rw [he,h.property,B.word]
  have hv := shuffle_spec (p.trans e.toEmbedding) B.put
    (fun x => (f.symm x).1) agree l.entries
  exact ⟨⟨t.join,t.join_score,iso (e.trans v),fun o i => (hv.1 _).trans (he o i)⟩,
    rfl,h.val,h.property,fun a x => hv.2 (a,x) (l.covers _)⟩

end Cut
end ThinMatmul.LiveChart
