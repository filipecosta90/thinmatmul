import StraightMatrix
import ThinMatmul.GroupedRectCrop

namespace ThinMatmul.Straight
open FiniteFormula (grid grid_nd)
open ScanCircuit (sumOn)
open GroupedRect.Recipe (extend)
variable {I J O W : Type} {a b c d e f n m k : Nat}

theorem Can.par {F : Input I → Input O} (h : Can n F) (s : Schedule J) :
    Can (s.size*n) (fun v : Input (J × I) => fun o : J × O =>
      F (fun i => v (o.1,i)) o.2) := by
  intro A r x z hx
  have val := Spent.each (r:=r) (n:=n) s.entries
    (fun j u => ∀ o, u (fun w => F (fun i => x w (j,i)) o))
    (fun j _ _ up v o => up (v o))
    (fun j _ u up => h _ u (fun w i => x w (j,i)) (up z) (fun i => up (hx _)))
  exact val.post fun _ _ p o => p o.1 (s.covers _) o.2

theorem Can.route {L R : Type} {F : Input I → Input O} (h : Can n F)
    (u : I → L) (v : R → O) :
    Can n (fun w : Input L => fun o : R => F (w ∘ u) (v o)) :=
  fun _ r x z hx => (h _ r (fun a => x a ∘ u) z (fun i => hx (u i))).post
    (fun _ _ p o => p (v o))

theorem package (s : Schedule W) (nd : s.entries.Nodup)
    (x : Input (Grid a b) → Input W) (y : Input (Grid b c) → Input W)
    (z : Input W → Input (Grid a c))
    (hx : Can n x) (hy : Can m y) (hz : Can k z)
    (test : ∀ A B o, z (fun w => x A w * y B w) o = prodAt A B o) :
    ∃ P : MM a b c, P.Correct ∧ P.products = s.size ∧ P.work ≤ n+m+s.size+k := by
  obtain ⟨X,lX,eX⟩ := Can.compile (F:=x) hx
  obtain ⟨Y,lY,eY⟩ := Can.compile (F:=y) hy
  obtain ⟨Z,lZ,eZ⟩ := Can.compile (F:=z) hz
  refine ⟨⟨_,s,nd,X,Y,Z⟩,?_,rfl,Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add lX lY) _) lZ⟩
  intro A B o
  change Z.eval (fun w => X.eval A w * Y.eval B w) o = _
  rw [eX,eY,eZ]
  exact test A B o

theorem extension_ok (a b : Nat) (d e : Nat) :
    Can 0 (extend (a:=a) (b:=b) (N:=d) (M:=e) (K:=Int)) := by
  intro A r x z hx
  refine Spent.pure ?_
  intro p
  simp only [extend]
  split <;> try exact z
  split <;> first | exact z | exact hx _

theorem Bilinear.crop {P : MM a b c} (ok : P.Correct) (rows : d ≤ a) (inner : e ≤ b)
    (cols : f ≤ c) : ∃ Q : MM d e f, Q.Correct ∧ Q.products = P.products ∧ Q.work ≤ P.work := by
  let project := fun i : Grid d f => (Fin.castLE rows i.1,Fin.castLE cols i.2)
  have hz : Can P.z.gates.length (fun v => P.z.eval v ∘ project) :=
    fun _ r x z hx => (P.z.can _ r x z hx).post fun _ _ h i => h (project i)
  have hx := Can.seq (F:=extend (a:=a) (b:=b) (N:=d) (M:=e)) (G:=P.x.eval)
    (extension_ok a b d e) P.x.can
  have hy := Can.seq (F:=extend (a:=b) (b:=c) (N:=e) (M:=f)) (G:=P.y.eval)
    (extension_ok b c e f) P.y.can
  simp only [Nat.zero_add] at hx hy
  refine package P.wires P.nd _ _ _ hx hy hz ?_
  intro X Y o
  change P.calcZ (extend X) (extend Y) (project o) = _
  rw [ok]
  let g (j : Fin e) := X (o.1,j) * Y (j,o.2)
  refine Eq.trans ?_ ((Panel.total_fin b
    (fun j => if h : j < e then g ⟨j,h⟩ else 0)).trans (Panel.total_pad inner g))
  apply Panel.total_congr
  intro j _
  by_cases hj : j.val < e <;> simp [project,extend,hj,g]

theorem direct (a b c : Nat) : ∃ P : MM a b c, P.Correct ∧
    P.products = a*c*b ∧ P.work ≤ 2*(a*c*b) := by
  let s := (grid a c).pair (Schedule.fin b)
  let x := fun v : Input (Grid a b) => fun t : Grid a c × Fin b => v (t.1.1,t.2)
  let y := fun v : Input (Grid b c) => fun t : Grid a c × Fin b => v (t.2,t.1.2)
  let z := fun v : Input (Grid a c × Fin b) => fun o : Grid a c =>
    sumOn (List.finRange b) (fun i => v (o,i))
  have hx : Can 0 x := fun _ _ _ _ h => Spent.pure (fun _ => h _)
  have hy : Can 0 y := fun _ _ _ _ h => Spent.pure (fun _ => h _)
  have hz : Can ((grid a c).size*b) z := by
    intro A r v ho h
    have t := Spent.each (r:=r) (n:=b) (grid a c).entries
      (fun o u => u (fun i => z (v i) o)) (fun _ _ _ up val => up val)
      (fun o _ _ up => (Spent.total (List.finRange b) (fun i j => v i (o,j)) (up ho)
        (fun _ _ => up (h _))).relax (Nat.le_of_eq List.length_finRange))
    exact t.post (fun _ _ q i => q i ((grid a c).covers _))
  obtain ⟨P,ok,pr,w⟩ := package s (Dense.distinct_pair _ _ grid_nd (List.nodup_finRange _))
    x y z hx hy hz (fun _ _ _ => rfl)
  simp only [s,grid,Schedule.size_pair,Schedule.size_fin,Nat.zero_add] at pr w
  exact ⟨P,ok,pr,by rw [Nat.two_mul];exact w⟩

end ThinMatmul.Straight
