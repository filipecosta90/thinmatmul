import RamProbeArchive

/-! Meter array joins, guarded selectors and variable-length collections.
A disjoint pair selects only one of the two output functions, hence
the maximum in the bound for a collection. -/
namespace ThinMatmul.WordRAM.Flat.Probe
open Straight Panel
open Straight.Add
variable {I J O L : Type} {P : Straight.Add I O} {Q : Straight.Add I J} {m n : ℕ}

def select (p : Probe P m) (f : J → O) : Probe (P.select f) (m+1) where
  body := p.body
  inspect x := let a := p.inspect (f x); (a.1,a.2+1)
  gates := p.gates
  output _ := p.output _
  setup := p.setup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ m)))
  access _ := Nat.succ_le_succ (p.access _)

def trim (p : Probe P m) (f : J → Option O) : Probe (P.trim f) (m+1) where
  body := p.body
  inspect x := match f x with
    | none => (none,1)
    | some y => let z := p.inspect y; (z.1,z.2+1)
  gates := p.gates
  output x := by cases h : f x <;> simp only [h,Straight.Add.trim,Option.bind,p.output]
  setup := p.setup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ m)))
  access x := by
    split
    · exact Nat.succ_pos m
    · exact Nat.succ_le_succ (p.access _)

def pair (p : Probe P m) (q : Probe Q n) : Probe (P.pair Q) (max m n) where
  body :=
    let a := p.body
    let b := q.body
    (a.1 ++ b.1.map (move a.1.length (fun i => some (.inl i))),a.2+b.2)
  inspect
    | .inl x =>
      let a := p.inspect x
      (keep p.body.1.length a.1,a.2)
    | .inr y =>
      let a := q.inspect y
      (link p.body.1.length (fun i => some (.inl i)) a.1,a.2)
  gates := by simp only [p.gates,q.gates,Straight.Add.pair,attach]
  output x := by cases x <;> simp only [p.gates,p.output,q.output] <;> rfl
  setup := by
    rw [pair_size,mul_add]
    exact Nat.add_le_add
      (p.setup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..))))
      (q.setup.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right ..))))
  access
    | .inl x => (p.access x).trans (le_max_left ..)
    | .inr x => (q.access x).trans (le_max_right ..)

def empty : Probe (⟨[],fun _ => none⟩ : Straight.Add I O) 0 :=
  ⟨([],0),fun _ => (none,0),rfl,fun _ => rfl,Nat.zero_le _,fun _ => le_rfl⟩

def gather [DecidableEq J] (F : J → Straight.Add I O) (b : ℕ)
    (h : ∀ j, Probe (F j) ((F j).gates.length+b)) :
    (l : List J) → Probe (Straight.Add.collect F l)
      ((Straight.Add.collect F l).gates.length+b+l.length)
  | [] => empty.relax (Nat.zero_le _)
  | i::l => by
    rw [Straight.Add.collect]
    exact (((gather F b h l).pair (h i)).select _).relax
      (by rw [select_size,pair_size,List.length_cons];omega)

def diff (minus : Bool) {P Q : Straight.Add I Unit} (p : Probe P m) (q : Probe Q n) :
    Probe (Straight.Add.diff minus P Q) (max m n + 1) :=
  (p.pair q).seq (leaf _)

def loose (p : Probe P m) : Probe P (P.gates.length+m) := p.relax (Nat.le_add_left ..)

def repeatOn [DecidableEq J] (p : Probe P m) (l : List J) :
    Probe (P.repeatOn l) (m+1) where
  body :=
    if l.length=0 then ([],0)
    else ((Repeat.copies (⟨p.body.1,P.out⟩ : Straight.Add I O) l).1,p.body.2)
  inspect x :=
    let w := p.inspect x.2
    let A : Straight.Add I O := ⟨p.body.1,fun _ => w.1⟩
    ((Repeat.find A l.length l x).1,w.2+1)
  gates := by
    split
    · rename_i h;rw [List.length_eq_zero_iff.mp h];rfl
    · rw [p.gates];exact Repeat.copies_ok P l
  output x := by
    simp only [p.output,p.gates,fixed]
    exact (Repeat.find_ok P l x).1
  setup := by
    rw [Straight.Add.repeat_size]
    split
    · exact Nat.zero_le _
    · rename_i h
      exact p.setup.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_succ _))
        (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)))
  access x := Nat.succ_le_succ (p.access _)

end ThinMatmul.WordRAM.Flat.Probe

namespace ThinMatmul.WordRAM.Flat.Probe
open Straight
open Straight.Add
variable {I J O : Type}

/-- Constant cap for all branches. -/
def uniform [DecidableEq J] (F : J → Straight.Add I O) (b : ℕ)
    (h : ∀ j, Probe (F j) b) :
    (l : List J) → Probe (Straight.Add.collect F l) (b+l.length)
  | [] => empty.relax (Nat.zero_le _)
  | i::l => by
    rw [Straight.Add.collect]
    exact (((uniform F b h l).pair (h i)).select _).relax
      (by rw [List.length_cons];omega)

def accumulate : List I → List (Gate I) × Wire I × ℕ
  | [] => ([],none,0)
  | j::l =>
    let a := accumulate l
    let g := (false,some (Sum.inl j),keep a.1.length a.2.1)
    (a.1++[g],some (.inr a.1.length),a.2.2+2*a.1.length+1)

theorem sum_spec (l : List I) :
    (accumulate l).1 = (totalCode l).gates ∧
    (accumulate l).2.1 = (totalCode l).out () ∧
    (accumulate l).2.2 = l.length^2 := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i l ih =>
    rw [accumulate,totalCode,List.length_cons]
    simp only [ih.1,ih.2.1,ih.2.2]
    refine ⟨rfl,?_,by rw [totalCode_size];ring⟩
    change some (Sum.inr _) = some (Sum.inr (_+0))
    rw [add_zero]

def summing (l : List I) : Probe (totalCode l) 1 where
  body := ((accumulate l).1,0)
  inspect _ := ((accumulate l).2.1,1)
  gates := (sum_spec _).1
  output
    | () => (sum_spec _).2.1
  setup := Nat.zero_le _
  access _ := le_rfl

end ThinMatmul.WordRAM.Flat.Probe
