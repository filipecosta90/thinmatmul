import StraightBind
import StraightPermute
import StraightReorient

namespace ThinMatmul.Straight.Bilinear
open GroupedRect.Recipe (extend)
variable {I J O W : Type} {a b c d e f : Nat}

def package (s : Schedule W) (nd : s.entries.Nodup)
    (x : Add I W) (y : Add J W) (z : Add W O) : Bilinear I J O :=
  ⟨W,s,nd,x,y,z⟩

theorem package_eval (s : Schedule W) (nd : s.entries.Nodup)
    (x : Add I W) (y : Add J W) (z : Add W O) (A : Input I) (B : Input J) :
    (package s nd x y z).calcZ A B = z.eval (fun w => x.eval A w*y.eval B w) := rfl

theorem package_spec (s : Schedule W) (nd : s.entries.Nodup)
    (x : Add (Grid a b) W) (y : Add (Grid b c) W) (z : Add W (Grid a c))
    (test : ∀ A B o, z.eval (fun w => x.eval A w*y.eval B w) o = prodAt A B o) :
    (package s nd x y z).Correct ∧ (package s nd x y z).products = s.size ∧
      (package s nd x y z).work = x.gates.length+y.gates.length+s.size+z.gates.length :=
  ⟨test,rfl,rfl⟩

def pad (a b d e : Nat) : Add (Grid d e) (Grid a b) :=
  ⟨[],fun p => if h : p.1.val < d then
    if t : p.2.val < e then some (.inl (⟨p.1.val,h⟩,⟨p.2.val,t⟩)) else none else none⟩

theorem pad_eval (a b : Nat) (X : Input (Grid d e)) : (pad a b d e).eval X = extend X := by
  funext i
  simp only [pad,Add.eval,extend,List.foldl_nil]
  split <;> try split
  all_goals rfl

def cropCode (P : MM a b c) (rows : d ≤ a) (_inner : e ≤ b) (cols : f ≤ c) : MM d e f :=
  package P.wires P.nd ((pad a b d e).seq P.x) ((pad b c e f).seq P.y)
    (P.z.route id (fun i => (Fin.castLE rows i.1,Fin.castLE cols i.2)))

theorem cropCode_spec (P : MM a b c) (ok : P.Correct)
    (rows : d ≤ a) (inner : e ≤ b) (cols : f ≤ c) :
    (P.cropCode rows inner cols).Correct ∧ (P.cropCode rows inner cols).products = P.products ∧
    (P.cropCode rows inner cols).work = P.work := by
  refine ⟨?_,rfl,?_⟩
  · intro X Y o
    simp only [cropCode,package_eval,Add.seq_eval,pad_eval,Add.route_eval]
    let project := fun i : Grid d f => (Fin.castLE rows i.1,Fin.castLE cols i.2)
    change P.calcZ (extend X) (extend Y) (project o) = _
    rw [ok]
    let g (j : Fin e) := X (o.1,j) * Y (j,o.2)
    refine Eq.trans ?_ ((Panel.total_fin b
      (fun j => if h : j < e then g ⟨j,h⟩ else 0)).trans (Panel.total_pad inner g))
    apply Panel.total_congr
    intro j _
    by_cases hj : j.val < e <;> simp [project,extend,hj,g]
  · simp [cropCode,work,package,products,pad]

def flipCode (P : MM a b c) : MM c b a :=
  package P.wires P.nd (P.y.route Prod.swap id) (P.x.route Prod.swap id)
    (P.z.route id Prod.swap)

theorem flipCode_spec (P : MM a b c) (ok : P.Correct) :
    P.flipCode.Correct ∧ P.flipCode.products = P.products ∧ P.flipCode.work = P.work := by
  refine ⟨?_,rfl,?_⟩
  · intro x y o
    simp only [flipCode,package_eval,Add.route_eval]
    refine Eq.trans ?_ ((ok (y ∘ Prod.swap) (x ∘ Prod.swap) o.swap).trans ?_)
    · apply congrArg (fun t => P.z.eval t o.swap)
      funext i
      exact Int.mul_comm _ _
    exact Panel.total_congr _ (fun _ _ => Int.mul_comm _ _)
  · simp only [work,flipCode,package,products,Add.route_size,Nat.add_comm P.y.gates.length]

end ThinMatmul.Straight.Bilinear
