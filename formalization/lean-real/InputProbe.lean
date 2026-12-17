import InputWords

/-! Deterministic adaptive probes of the packed input. A node can pick a
new address using the complete transcript. Work independent of the packed
input, including reads of the fixed second matrix, is free in this model. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace ThinMatmul.WordRAM.Input
open PackedRam (width width_bounds blocks blocks_bounds)
open Straight (Grid)
open Monic (V digits op)
variable {p r n m g W i j k : ℕ}


inductive Tree (A : Type) where
  | done : A → Tree A
  | read : ℕ → (ℕ → Tree A) → Tree A

namespace Tree
variable {A : Type}

def run (memory : ℕ → ℕ) : Tree A → A × List ℕ
  | .done a => (a,[])
  | .read i next =>
    let q := run memory (next (memory i))
    (q.1,i::q.2)

theorem indistinguishable {x y : ℕ → ℕ} (t : Tree A)
    (same : ∀ i ∈ (t.run x).2, x i = y i) : t.run x = t.run y := by
  induction t with
  | done => rfl
  | read i next ih =>
    have atHead := same i List.mem_cons_self
    have tail := ih (x i) (fun j h => same j (List.mem_cons_of_mem _ h))
    rw [run,run,←atHead,tail]

theorem sensitive {x y : ℕ → ℕ} (t : Tree A)
    (same : ∀ j, j≠i → x j = y j)
    (ne : (t.run x).1 ≠ (t.run y).1) : i ∈ (t.run x).2 := by
  by_contra bad
  exact ne (congrArg Prod.fst (t.indistinguishable
    (fun j hj => same j (by rintro rfl; exact bad hj))))

end Tree

def Good (hp : 2≤p) (hr : 0<r) (hm : 0<m) (W : ℕ) (Q : List ℕ)
    (t : Tree (Output p r n m)) :=
  ∀ X : Square p r n, (t.run (lookup (pack hp W X))).1 = answer Q hr hm X

abbrev trace (t : Tree (Output p r n m)) := (t.run (fun _ => 0)).2

variable {Q : List ℕ} {T : Tree (Output p r n m)}
  {hp : 2≤p} {hr : 0<r} {hm : 0<m}

theorem probe_bit (hw : 0<W) (good : Good hp hr hm W Q T) (a : Position p r n) :
    a.offset / W ∈ trace T := by
  have z : (fun _ => 0) = lookup (pack hp W (0 : Square p r n)) := by
    funext j;exact (word_zero hp hr hw _).symm
  apply T.sensitive (y:=lookup (pack hp W (flip a)))
  · intro j ne
    rw [flip_word hp hr hw,ite_eq_right ne]
  · rw [z,good,good]
    intro e
    exact changes hp Q hr hm a (congrFun (congrFun e.symm _) _)

theorem every_word (hw : 0<W) (good : Good hp hr hm W Q T) :
    ∀ i < blocks (length n r p) W, i ∈ trace T := by
  intro i hi
  have h : i*W < length n r p := by
    have u := Nat.mul_le_mul_right W hi
    change (i+1)*W ≤ _ at u
    rw [Nat.succ_mul] at u
    have q := (blocks_bounds (length n r p) hw).2
    omega
  obtain ⟨a,ha⟩ := locate h
  have z := probe_bit hw good a
  rwa [ha,Nat.mul_div_cancel _ hw] at z

theorem forced (hw : 0<W) (good : Good hp hr hm W Q T) :
    blocks (length n r p) W ≤ (trace T).length := by
  have h := every_word hw good
  have inc : List.range (blocks (length n r p) W) ⊆ trace T :=
    fun _ i => h _ (List.mem_range.mp i)
  simpa only [List.length_range] using List.nodup_range.length_le_of_subset inc

end ThinMatmul.WordRAM.Input
