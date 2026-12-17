import Straight

namespace ThinMatmul.Straight
open Lean.Grind Universal
universe u v w
variable {I J O : Type} {U : Type u} {V : Type v} {W : Type w}
variable [IntModule U] [IntModule V] [IntModule W]

def form (s : List (Form I)) : Wire I → Form I
  | none => .zero
  | some (.inl i) => .read i
  | some (.inr t) => s[t]?.getD .zero

def build (s : List (Form I)) (g : Gate I) : List (Form I) :=
  let a := form s g.2.1
  let b := form s g.2.2
  s ++ [if g.1 then a.sub b else a.add b]

theorem read_map (x : I → U) (s : List (Form I)) (i : Wire I) :
    read x (s.map (linear x)) i = linear x (form s i) := by
  rcases i with _ | (i|i)
  · rfl
  · rfl
  simp only [read,form,List.getElem?_map]
  cases s[i]? <;> rfl

theorem build_eval (x : I → U) (l : List (Gate I)) (s : List (Form I)) :
    l.foldl (step x) (s.map (linear x)) = (l.foldl build s).map (linear x) := by
  induction l generalizing s with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons,List.foldl_cons,← ih]
    apply congrArg (fun z => l.foldl (step x) z)
    simp only [step,read_map,build,List.map_append,List.map_cons,List.map_nil]
    split <;> rfl

def Add.formula (P : Add I O) (o : O) := form (P.gates.foldl build []) (P.out o)

theorem Add.eval_formula (P : Add I O) (x : I → U) (o : O) :
    P.eval x o = linear x (P.formula o) := by
  simp only [eval,formula,show P.gates.foldl (step x) [] =
    ((P.gates.foldl build []).map (linear x)) from build_eval x _ [],read_map]

theorem Add.eval_int (P : Add I O) (x : I → Int) (o : O) :
    P.eval x o = (P.formula o).eval x := by
  rw [eval_formula]
  generalize P.formula o = t
  induction t <;> simp only [linear,Form.eval, *]

namespace Bilinear
variable (P : Bilinear I J O)
def tree (s : Schedule O) : Circuit I J O :=
  ⟨P.W,P.wires,s,P.x.formula,P.y.formula,P.z.formula⟩

theorem eval_tree (μ : Biadditive U V W) (s : Schedule O) (x : I → U) (y : J → V) :
    P.eval μ x y = Universal.eval μ (P.tree s) x y := by
  funext i
  simp only [Bilinear.eval,tree,Universal.eval,Add.eval_formula]

theorem int_tree (s : Schedule O) (x : I → Int) (y : J → Int) :
    P.calcZ x y = (P.tree s).eval x y := by
  funext i
  simp only [calcZ,Circuit.eval,tree,Add.eval_int]

variable {a b c : Nat} {Q : MM a b c}
theorem universal (ok : Q.Correct) (μ : Biadditive U V W)
    (x : Grid a b → U) (y : Grid b c → V) (i : Grid a c) :
    Q.eval μ x y i =
      ((List.finRange b).map (fun j => μ.apply (x (i.1,j)) (y (j,i.2)))).sum := by
  let s := (Schedule.fin a).pair (Schedule.fin c)
  let p := (List.finRange b).map (fun j => ((i.1,j),(j,i.2)))
  rw [eval_tree Q μ s]
  have h : ∀ u v, (Q.tree s).eval (Universal.unit u) (Universal.unit v) i =
      intTarget p (Universal.unit u) (Universal.unit v) := by
    intro u v
    rw [← int_tree,ok]
    simp only [intTarget,p,List.map_map,Function.comp_def]
  rw [transfer μ ((Schedule.fin a).pair (Schedule.fin b))
    ((Schedule.fin b).pair (Schedule.fin c)) (Q.tree s) i p h]
  simp only [target,p,List.map_map,Function.comp_def]

end Bilinear
end ThinMatmul.Straight
