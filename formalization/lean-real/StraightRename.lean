import StraightCompile

/-! Relabel signed input and output ports. -/
namespace ThinMatmul.Straight.Rename
variable {I J O V : Type} {n : Nat}
def rewire (f : I → J) (n : Nat) : Wire I → Wire J
  | none => none
  | some (.inl i) => some (.inl (f i))
  | some (.inr j) => if j < n then some (.inr j) else none

def relabel (P : Straight.Add I O) (f : I → J) (g : V → O) : Straight.Add J V :=
  let w := rewire f P.gates.length
  ⟨P.gates.map (fun t => (t.1,w t.2.1,w t.2.2)),fun v => w (P.out (g v))⟩

theorem read_rewire (x : J → Int) (f : I → J) (v : List Int) (sz : v.length ≤ n)
    (w : Wire I) : Straight.read x v (rewire f n w) = Straight.read (x ∘ f) v w := by
  rcases w with _ | (i|j)
  · rfl
  · rfl
  · rw [rewire]
    split
    · rfl
    · simp [Straight.read,List.getElem?_eq_none (by omega : v.length ≤ j)]

theorem rewire_gates (x : J → Int) (f : I → J) (v : List Int)
    (L : List (Gate I)) (sz : v.length+L.length ≤ n) :
    (L.map (fun t => (t.1,rewire f n t.2.1,rewire f n t.2.2))).foldl (step x) v =
      L.foldl (step (x ∘ f)) v := by
  induction L generalizing v with
  | nil => rfl
  | cons t L ih =>
    rw [List.length_cons] at sz
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    simp only [step,read_rewire x f v (by omega : v.length ≤ n)]
    exact ih _ (by simp;omega)

theorem eval_relabel (P : Straight.Add I O) (f : I → J) (g : V → O)
    (x : J → Int) (i : V) :
    (relabel P f g).eval x i = P.eval (x ∘ f) (g i) := by
  simp only [relabel,Straight.Add.eval]
  rw [rewire_gates _ _ _ _ (by simp)]
  exact read_rewire x f _ (by rw [step_length];simp) _


end ThinMatmul.Straight.Rename
