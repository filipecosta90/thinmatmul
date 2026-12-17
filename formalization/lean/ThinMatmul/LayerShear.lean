import ThinMatmul.LayerProduct

/-!
# Concrete rows of the three shears

For each matched pair the alternative coefficients are the entries
of a power of the factor or its inverse. Repetitions in the supplied
coordinate schedule are removed only when extracting coefficients.
-/
namespace ThinMatmul.Layer
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.GradedExpansion.Plan (sumOn sumOn_nil sumOn_cons)
universe u
variable {K : Type u} [CommRing K] {I : Type} [DecidableEq I] {P h : Nat}

private def unique : List I → List I
  | [] => []
  | i::l => if i ∈ l then unique l else i :: unique l

omit [CommRing K] in
private theorem uniq (l : List I) :
    (unique l).length ≤ l.length ∧ (unique l).Nodup ∧ ∀ i, i ∈ unique l ↔ i ∈ l := by
  induction l with
  | nil => simp [unique]
  | cons i l ih =>
    rw [unique]
    split
    · exact ⟨Nat.le_trans ih.1 (Nat.le_succ _),ih.2.1,fun j => by
        rw [ih.2.2,List.mem_cons]; grind⟩
    · rename_i no
      simp only [List.length_cons,List.nodup_cons,ih.2.2,List.mem_cons]
      exact ⟨Nat.succ_le_succ ih.1,⟨no,ih.2.1⟩,fun _ => trivial⟩

def delta (i : I) : I → K := fun j => if j = i then 1 else 0

theorem matrix_row (f : Op K I) (lin : Linear f) (rows : Schedule I) (j : I) (v : I → K) :
    sumOn (unique rows.entries) (fun i => f (delta i) j * v i) = f v j := by
  suffices aux : ∀ l : List I, l.Nodup → ∀ x : I → K, (∀ i, i ∉ l → x i = 0) →
      sumOn l (fun i => f (delta i) j * x i) = f x j by
    exact aux _ (uniq rows.entries).2.1 v fun i ni =>
      False.elim (ni (((uniq rows.entries).2.2 i).mpr (rows.covers i)))
  intro l
  induction l with
  | nil =>
    intro _ x hx
    rw [show x = fun _ => 0 by funext i; exact hx i (by simp),lin.zero,sumOn_nil]
  | cons i l ih =>
    intro nd x hx
    let y := fun k => if k = i then 0 else x k
    have eq : x = plus (scale (x i) (delta i)) y := by
      funext k
      by_cases h : k = i
      · subst k; simp [y,delta,plus,scale,Semiring.mul_one,Semiring.add_zero]
      · simp [y,delta,plus,scale,h,Semiring.mul_zero,AddCommMonoid.zero_add]
    have rest : sumOn l (fun a => f (delta a) j * x a) = f y j := by
      have ht := List.nodup_cons.mp nd
      refine Eq.trans ?_ (ih ht.2 y ?_)
      · unfold sumOn
        apply congrArg List.sum
        apply List.map_congr_left
        intro a ha
        have : a ≠ i := by intro e; subst a; exact ht.1 ha
        simp [y,this]
      · intro a ha
        unfold y
        split
        · rfl
        · exact hx a (by simp [*])
    have he := congrFun (congrArg f eq) j
    rw [lin.add,lin.mul] at he
    rw [sumOn_cons,rest]
    simp only [scale,plus] at he
    grind

def cross (rows : Schedule I) (fit : rows.size ≤ P) (z : Slots h I)
    (r a : K) (f : Op K I) (src : Fin (h+1)) : Row K (Slots h I) P where
  main := (z,r)
  extra := (unique rows.entries).map fun i => ((src,i),a * f (delta i) z.2)
  fit := by rw [List.length_map]; exact Nat.le_trans (uniq _).1 fit

theorem cross_eval (rows : Schedule I) (fit : rows.size ≤ P) (z : Slots h I)
    (r a : K) (f : Op K I) (lin : Linear f) (src : Fin (h+1)) (v : Vec K (Slots h I)) :
    (cross rows fit z r a f src).eval v = r*v z + a*f (slice v src) z.2 := by
  have base := matrix_row f lin rows z.2 (slice v src)
  rw [← base]
  simp only [Row.eval, Row.read, cross, sumOn, List.map_map, Function.comp_def,
    Semiring.mul_assoc]
  generalize unique rows.entries = xs
  induction xs with
  | nil => simp [Semiring.mul_zero]
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,slice] at ih ⊢
    grind

variable (iso : Iso K I) (rows : Schedule I) (fit : rows.size ≤ P) (h p : Nat) (r : K)
include fit

def up : Axis K (Slots h I) P where
  rows := (Schedule.fin (h+1)).pair rows
  source z := decide (right p z.1)
  step z := if left p z.1 then
      cross rows fit z r r (iso.power (z.1.val+1)).f (SpareCopies.next z.1)
    else Row.single z r
  main z := by split <;> rfl
  rising z e he := by
    split at he
    · rename_i hl
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      simp [disjoint p _ hl,(paired p hl).1]
    · exact False.elim (List.not_mem_nil he)

def down : Axis K (Slots h I) P where
  rows := (Schedule.fin (h+1)).pair rows
  source z := decide (left p z.1)
  step z := if right p z.1 then
      cross rows fit z r (-r) (iso.power z.1.val).g (prev z.1)
    else Row.single z r
  main z := by split <;> rfl
  rising z e he := by
    split at he
    · rename_i hr
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      have nl : ¬left p z.1 := fun h => disjoint p _ h hr
      simp [nl,(paired' p hr).1]
    · exact False.elim (List.not_mem_nil he)

theorem run_up : applyStep (up iso rows fit h p r).step = scale r ∘ upper iso p := by
  funext v z
  simp only [applyStep, up, Function.comp_apply, scale, upper]
  split
  · rw [cross_eval _ _ _ _ _ _ (iso.power _).lf]; grind
  · rw [Row.eval_single]

theorem run_down : applyStep (down iso rows fit h p r).step = scale r ∘ lower iso p := by
  funext v z
  simp only [applyStep, down, Function.comp_apply, scale, lower]
  split
  · rw [cross_eval _ _ _ _ _ _ (iso.power _).lg]; grind
  · rw [Row.eval_single]

end ThinMatmul.Layer
