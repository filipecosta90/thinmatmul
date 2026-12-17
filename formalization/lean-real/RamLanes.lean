import RamChip

/-! Lift the additive presentation to a tuple. Compact codes concatenate
in lane order. Coordinates from different lanes have zero product. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}


def atLane (i : Fin g) (d : Digit A) : Digit (Fin g → A) where
  m := d.m
  large := d.large
  get := d.get.comp (Pi.evalAddMonoidHom _ i)
  base := Pi.single i d.base

def layout (l : List (Digit A)) (g : ℕ) :=
  (List.finRange g).flatMap (fun i => l.map (atLane i))

def together (g : ℕ) (μ : A →+ A →+ A) : (Fin g → A) →+ (Fin g → A) →+ (Fin g → A) where
  toFun x := {
    toFun := fun y i => μ (x i) (y i)
    map_add' := fun u v => by funext i;simp
    map_zero' := by funext i;simp }
  map_zero' := by ext y i; simp
  map_add' := fun u v => by ext y i; simp

theorem length_layout (l : List (Digit A)) (g : ℕ) : (layout l g).length = g*l.length := by
  unfold layout
  have e (is : List (Fin g)) :
      (is.flatMap (fun i => l.map (atLane i))).length = is.length*l.length := by
    induction is with
    | nil => simp
    | cons i is ih => simp [ih,Nat.succ_mul,add_comm]
  rw [e,List.length_finRange]

theorem bits_atLane (p : ℕ) (l : List (Digit A)) (i : Fin g) :
    lengthBits p (l.map (atLane i)) = lengthBits p l := by
  simp [lengthBits,List.map_map]
  rfl

theorem bits_layout (p : ℕ) (l : List (Digit A)) (g : ℕ) :
    lengthBits p (layout l g) = g*lengthBits p l := by
  have e (is : List (Fin g)) :
      lengthBits p (is.flatMap (fun i => l.map (atLane i))) = is.length*lengthBits p l := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons,lengthBits,List.map_append,List.sum_append,
        ← lengthBits,← lengthBits,bits_atLane,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  unfold layout
  rw [e,List.length_finRange]

theorem layout_valid (l : List (Digit A)) (g : ℕ) (ok : Valid l) : Valid (layout l g) := by
  intro x
  funext j
  let v := fun (d : Digit (Fin g → A)) => d.val x • d.base
  have row (i : Fin g) :
      (((l.map (atLane i)).map v).sum) j = if j = i then x j else 0 := by
    simp only [List.map_map]
    let ex := Pi.evalAddMonoidHom (fun _ : Fin g => A) j
    rw [show ((l.map (v ∘ atLane i)).sum) j = ex ((l.map (v ∘ atLane i)).sum) from rfl,
      ← List.sum_map_hom]
    by_cases e : j = i
    · subst i
      simp [v,atLane,ex,Digit.val,Function.comp_def] at *
      exact ok (x j)
    · simp [v,atLane,ex,Digit.val,Function.comp_def,e]
  have full (is : List (Fin g)) :
      (((is.flatMap (fun i => l.map (atLane i))).map v).sum) j =
        (is.map (fun i => if j = i then x j else 0)).sum := by
    induction is with
    | nil => rfl
    | cons i is ih => rw [List.flatMap_cons,List.map_append,List.sum_append,Pi.add_apply,
        row,ih,List.map_cons,List.sum_cons]
  rw [layout,full]
  rw [show ((List.finRange g).map fun i => if j = i then x j else 0) =
       List.ofFn (fun i => if j = i then x j else 0) from by simp [List.finRange,Function.comp_def]]
  simp [List.sum_ofFn]

theorem load_lane (p : ℕ) (l : List (Digit A)) (x : Fin g → A) (i : Fin g) :
    load p x (l.map (atLane i)) = load p (x i) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,load,load,ih]; rfl

theorem load_append (p : ℕ) (l r : List (Digit A)) (x : A) :
    load p x (l++r) = 2^lengthBits p l * load p x r + load p x l := by
  induction l with
  | nil => simp [load]
  | cons a l ih => rw [List.cons_append,load,ih,load,len_cons,pow_add];ring

def strands (s : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^s*strands s xs+x

theorem load_layout (p : ℕ) (l : List (Digit A)) (x : Fin g → A) :
    load p x (layout l g) = strands (lengthBits p l) (List.ofFn (fun i => load p (x i) l)) := by
  have e (is : List (Fin g)) : load p x (is.flatMap (fun i => l.map (atLane i))) =
      strands (lengthBits p l) (is.map (fun i => load p (x i) l)) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,load_append,bits_atLane,load_lane,ih,List.map_cons,strands]
  unfold layout
  rw [e]
  simp [List.finRange,Function.comp_def]

theorem load_only (p : ℕ) (l : List (Digit A)) (i : Fin g) (x : A) :
    load p (Pi.single i x) (layout l g) = 2^(i.val*lengthBits p l) * load p x l := by
  rw [load_layout]
  induction g with
  | zero => exact Fin.elim0 i
  | succ g ih =>
    rw [List.ofFn_succ,strands]
    cases i using Fin.cases with
    | zero =>
      have e : strands (lengthBits p l) (List.ofFn (fun _ : Fin g => load p (0:A) l)) = 0 := by
        exact (load_layout p l (0 : Fin g → A)).symm.trans (load_zero ..)
      simp only [Pi.single_apply,Fin.succ_ne_zero,↓reduceIte,e,mul_zero,zero_add,
        Fin.val_zero,zero_mul,pow_zero,one_mul]
    | succ i =>
      simp only [Pi.single_apply,Fin.succ_inj,Ne.symm (Fin.succ_ne_zero i),↓reduceIte,load_zero,
        add_zero,Fin.val_succ,Nat.succ_mul,pow_add]
      simp only [Pi.single_apply] at ih
      rw [ih];ring

end ThinMatmul.WordRAM
