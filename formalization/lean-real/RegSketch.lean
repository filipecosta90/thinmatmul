import StraightSourceDebitProject

/-! Structural wire names for the algebra networks. A tagged sum
introduces one leading digit, while passive copies prepend their index.
No search through a register enumeration is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace ThinMatmul.WireNames
open Transpose GroupedRect Layer Addressed
universe w
variable {K : Type w} {I O J T S : Type} {P r t B d s : ℕ}

inductive Shape : Type → Type 1
  | ord (n : ℕ) : Shape (Fin n)
  | bool : Shape Bool
  | unit : Shape Unit
  | plus {A B : Type} : Shape A → Shape B → Shape (A ⊕ B)
  | pair {A B : Type} : Shape A → Shape B → Shape (A × B)

namespace Shape

def depth : {R : Type} → Shape R → ℕ
  | _,.ord _ | _,.bool => 1
  | _,.unit => 0
  | _,.plus a b => max a.depth b.depth + 1
  | _,.pair a b => a.depth + b.depth + 1

def range : {R : Type} → Shape R → ℕ
  | _,.ord n => n
  | _,.bool => 2
  | _,.unit => 0
  | _,.plus a b => max 2 (max a.range b.range)
  | _,.pair a b => max a.range b.range

def name : {R : Type} → Shape R → R → List ℕ
  | _,.ord _,x => [x.val]
  | _,.bool,x => [x.toNat]
  | _,.unit,_ => []
  | _,.plus a _,.inl x => 0 :: a.name x
  | _,.plus _ b,.inr x => 1 :: b.name x
  | _,.pair a b,(x,y) => a.name x ++ b.name y

theorem parse {R : Type} (s : Shape R) (x y : R) (l t : List ℕ)
    (e : s.name x ++ l = s.name y ++ t) : x = y ∧ l = t := by
  induction s generalizing l t with
  | ord n => simp [name,Fin.val_inj] at e; exact e
  | bool => cases x <;> cases y <;> simp_all [name]
  | unit => simp_all [name]
  | plus a b ha hb =>
    cases x <;> cases y <;> simp [name] at e
    · simpa using ha _ _ _ _ e
    · simpa using hb _ _ _ _ e
  | pair a b ha hb =>
    obtain ⟨x,w⟩ := x
    obtain ⟨u,v⟩ := y
    rw [name,name,List.append_assoc,List.append_assoc] at e
    obtain ⟨rfl,g⟩ := ha _ _ _ _ e
    obtain ⟨rfl,rfl⟩ := hb _ _ _ _ g
    exact ⟨rfl,rfl⟩

theorem inj {R : Type} (s : Shape R) : Function.Injective s.name :=
  fun x y e => (s.parse x y [] [] (by simpa using e)).1

theorem short {R : Type} (s : Shape R) (x : R) :
    (s.name x).length ≤ s.depth ∧ ∀ i ∈ s.name x, i < s.range := by
  induction s with
  | ord n => simp [name,depth,range]
  | bool => cases x <;> decide
  | unit => simp [name,depth]
  | plus a b ha hb =>
    cases x with
    | inl x =>
      simp only [name,List.length_cons,List.mem_cons,depth,range]
      refine ⟨by have := (ha x).1; omega, fun i h => ?_⟩
      rcases h with rfl|h
      · omega
      have := (ha x).2 i h
      omega
    | inr x =>
      simp only [name,List.length_cons,List.mem_cons,depth,range]
      refine ⟨by have := (hb x).1; omega, fun i h => ?_⟩
      rcases h with rfl|h
      · omega
      have := (hb x).2 i h
      omega
  | pair a b ha hb =>
    obtain ⟨x,y⟩ := x
    simp only [name,depth,range,List.length_append,List.mem_append]
    exact ⟨Nat.le_succ_of_le (Nat.add_le_add (ha x).1 (hb y).1),fun i h => h.elim
      (fun h => lt_max_of_lt_left ((ha x).2 _ h))
      (fun h => lt_max_of_lt_right ((hb y).2 _ h))⟩

end Shape

structure Labels (B d : ℕ) (R : Type) where
  form : Shape R
  short : form.depth ≤ d
  small : form.range ≤ B

def Labels.extend (v : Labels B d I) (h : d ≤ s) : Labels B s I :=
  ⟨v.form,v.short.trans h,v.small⟩

def Labels.plus (v : Labels B d I) (w : Labels B s J) (h : 2 ≤ B) :
    Labels B (max d s+1) (I ⊕ J) :=
  ⟨.plus v.form w.form,Nat.succ_le_succ (max_le_max v.short w.short),
    max_le h (max_le v.small w.small)⟩

def Labels.pair (v : Labels B d I) (w : Labels B s J) : Labels B (d+s+1) (I × J) :=
  ⟨.pair v.form w.form,Nat.succ_le_succ (Nat.add_le_add v.short w.short),max_le v.small w.small⟩

def Labels.ordinal (h : r ≤ B) : Labels B 1 (Fin r) := ⟨.ord _,le_rfl,h⟩

def Labels.zero (B : ℕ) : Labels B 0 Unit := ⟨.unit,le_rfl,Nat.zero_le _⟩

def bounded (B : ℕ) (N : Network K I O) := Labels B (N.gates.length + 10) N.Reg
def appendable (B : ℕ) (N : Network K I O) := (Nonempty I) ×' bounded B N

def graft {A : Network K I O} {D : Network K J T} (h : 2 ≤ B)
    (p : bounded B A) (q : appendable B D) (f : J → O) : bounded B (Bank.graft A D f) :=
  (Labels.plus p q.2 h).extend (by
    have pos : 0 < D.inputs.entries.length := by
      obtain ⟨j⟩ := q.1
      exact List.length_pos_of_mem (D.inputs.covers j)
    simp only [Bank.graft,Link.link,Bank.ports,List.length_append,List.length_map]
    omega)

def prefixLabels {J S : Type} [DecidableEq S] (a : WindowPower.Unpadded.Layout J S)
    (fs : List (Step K S P)) (p : Labels B 1 S) (h : 2 ≤ B) (v : Nonempty J) :
    appendable B (WindowPower.Unpadded.prefixNet a fs) :=
  ⟨v,(p.plus (p.plus (.zero _) h) h).extend (by omega)⟩

end ThinMatmul.WireNames
