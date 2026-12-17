import ThinMatmul.GroupedRectParallel

/-! Serial composition in the linear network language. A bridge
adds the outputs of the first register bank to the input registers
of the second, including all aliases in its scatter. -/
namespace ThinMatmul.GroupedRect.Link
open Lean.Grind Transpose
universe w
variable {K : Type w} [CommRing K] {R T I J O : Type} [DecidableEq R] [DecidableEq T]

def move (f : R → T) : Gate K R → Gate K T
  | .clear i => .clear (f i)
  | .scale c i => .scale c (f i)
  | .add i j => .add (f i) (f j)
  | .sub i j => .sub (f i) (f j)

omit [CommRing K] [DecidableEq R] [DecidableEq T] in
theorem move_cost (f : R → T) (gs : List (Gate K R)) :
    ((gs.map (move f)).map Gate.cost).sum = (gs.map Gate.cost).sum := by
  have same : Gate.cost ∘ (move (K := K) f) = Gate.cost := by funext k; cases k <;> rfl
  rw [List.map_map,same]

theorem move_run (f : R → T) (inj : ∀ {a b}, f a = f b ↔ a = b)
    (v : T → K) (gs : List (Gate K R)) :
    ((gs.map (move f)).foldl Gate.run v) ∘ f = gs.foldl Gate.run (v ∘ f) := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    congr 1
    funext i
    cases g <;> simp [move,Gate.run,put,inj]

omit [DecidableEq R] in
theorem move_fixed (f : R → T) (i : T) (out : ∀ a, i ≠ f a)
    (v : T → K) (gs : List (Gate K R)) :
    ((gs.map (move f)).foldl Gate.run v) i = v i := by
  induction gs generalizing v with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons,List.foldl_cons,ih]
    cases g <;> simp [move,Gate.run,put,out]

def bridge (a : J → R) (b : J → T) (j : J) : Gate K (R ⊕ T) :=
  .add (.inr (b j)) (.inl (a j))

theorem bridge_run (a : J → R) (b : J → T) (l : List J) (v : R ⊕ T → K) :
    ((l.map (bridge a b)).foldl Gate.run v) ∘ Sum.inr =
      l.foldl (fun u j => put u (b j) (u (b j) + v (.inl (a j)))) (v ∘ Sum.inr) := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih]
    simp only [bridge,Gate.run,put,reduceCtorEq,↓reduceIte,Function.comp_def,Sum.inr.injEq]
    rfl

omit [CommRing K] [DecidableEq R] [DecidableEq T] in
theorem bridge_cost (a : J → R) (b : J → T) (l : List J) :
    ((l.map (bridge (K := K) a b)).map Gate.cost).sum = l.length := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm]; rfl

variable (C : Network K I J) (D : Network K J O)

def link : Network K I O where
  Reg := C.Reg ⊕ D.Reg
  eqReg := by letI := C.eqReg; letI := D.eqReg; exact inferInstance
  regs := C.regs.either D.regs
  distinct := Dense.distinct_sum _ _ C.distinct D.distinct
  inputs := C.inputs
  outputs := D.outputs
  inDistinct := C.inDistinct
  outDistinct := D.outDistinct
  input := Sum.inl ∘ C.input
  output := Sum.inr ∘ D.output
  gates := C.gates.map (move Sum.inl) ++
    D.inputs.entries.map (bridge C.output D.input) ++ D.gates.map (move Sum.inr)

omit [CommRing K] in
theorem cost : (link C D).cost = C.cost + D.cost := by
  simp only [Network.cost,link,List.map_append,List.sum_append,move_cost,bridge_cost,Schedule.size]
  omega

theorem eval (x : I → K) : (link C D).eval x = D.eval (C.eval x) := by
  letI := C.eqReg
  letI := D.eqReg
  let f : C.Reg → C.Reg ⊕ D.Reg := Sum.inl
  let g : D.Reg → C.Reg ⊕ D.Reg := Sum.inr
  let v := scatter (f ∘ C.input) x C.inputs.entries
  let z := (C.gates.map (move f)).foldl Gate.run v
  have left : v ∘ f = scatter C.input x C.inputs.entries := by
    funext j
    rw [Function.comp_apply,show v = scatter (f ∘ C.input) x C.inputs.entries by rfl,
      scatter_at (C.regs.either D.regs) (link C D).distinct,scatter_at _ C.distinct]
    simp [MultiTensor.delta,f]
  have right : z ∘ g = fun _ => 0 := by
    funext j
    unfold z v
    rw [Function.comp_apply,move_fixed _ _ (by intro; simp [f,g]),
      scatter_at (C.regs.either D.regs) (link C D).distinct]
    simp [MultiTensor.delta,f,g,Semiring.mul_zero,ScanCircuit.sumOn_zero]
  have output : (fun j => z (.inl (C.output j))) = C.eval x := by
    have h : z ∘ f = C.gates.foldl Gate.run (v ∘ f) :=
      move_run f (by intros; simp [f]) _ _
    rw [left] at h
    exact congrArg (fun w => w ∘ C.output) h
  funext o
  let y := (D.inputs.entries.map (bridge C.output D.input)).foldl Gate.run z
  have eq : y ∘ g = scatter D.input (C.eval x) D.inputs.entries := by
    unfold y g
    rw [bridge_run]
    rw [show z ∘ Sum.inr = (fun _ => 0) from right,← output]
    rfl
  have last : ((D.gates.map (move g)).foldl Gate.run y) ∘ g =
      D.gates.foldl Gate.run (y ∘ g) :=
    move_run g (by intros; simp [g]) _ _
  rw [eq] at last
  simp only [Network.eval,link,List.foldl_append]
  exact congrFun last (D.output o)

end ThinMatmul.GroupedRect.Link
