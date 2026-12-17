import RamRoot

/-! A finite integer certificate check for a root template. Only
the elementary input pairs need to be run. -/
namespace ThinMatmul.WordRAM
open Straight Universal
variable {a b c n m : ℕ} {I J O V : Type}

def checkEntry (P : MM a b c) (x : Grid a b) (y : Grid b c) (o : Grid a c) : Bool :=
  decide (P.calcZ (unit x) (unit y) o =
    ((List.finRange b).map (fun j => unit x (o.1,j) * unit y (j,o.2))).sum)

def verify (P : MM a b c) (n : ℕ) : Bool :=
  decide (P.work ≤ n) &&
    (row a b).entries.all (fun x =>
      (row b c).entries.all (fun y =>
        (row a c).entries.all (fun o => checkEntry P x y o)))

theorem verify_iff (P : MM a b c) (n : ℕ) : verify P n ↔ P.work ≤ n ∧ P.Correct := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,checkEntry]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h x y o
    let s := row a c
    let v := (List.finRange b).map (fun j => ((o.1,j),(j,o.2)))
    have ok : ∀ i j, (P.tree s).eval (unit i) (unit j) o =
        intTarget v (unit i) (unit j) := by
      intro i j
      rw [← Bilinear.int_tree,h i ((row a b).covers i) j ((row b c).covers j)
        o ((row a c).covers o)]
      simp [intTarget,v,Function.comp_def]
    let μ : Biadditive ℤ ℤ ℤ := ⟨(· * ·),fun _ _ _ => add_mul ..,fun _ _ _ => mul_add ..⟩
    have z := transfer μ (row a b) (row b c) (P.tree s) o v ok x y
    rw [← Bilinear.eval_tree] at z
    simpa only [Bilinear.calcZ,Bilinear.eval,μ,target,v,List.map_map,Function.comp_def] using z
  · exact fun h i _ j _ k _ => h _ _ _

def rewire (f : I → J) (n : ℕ) : Wire I → Wire J
  | none => none
  | some (.inl i) => some (.inl (f i))
  | some (.inr j) => if j < n then some (.inr j) else none

def relabel (P : Straight.Add I O) (f : I → J) (g : V → O) : Straight.Add J V :=
  let w := rewire f P.gates.length
  ⟨P.gates.map (fun t => (t.1,w t.2.1,w t.2.2)),fun v => w (P.out (g v))⟩

theorem read_rewire (x : J → ℤ) (f : I → J) (v : List ℤ) (sz : v.length ≤ n)
    (w : Wire I) : Straight.read x v (rewire f n w) = Straight.read (x ∘ f) v w := by
  rcases w with _ | (i|j)
  · rfl
  · rfl
  · rw [rewire]
    split
    · rfl
    · simp [Straight.read,List.getElem?_eq_none (by omega : v.length ≤ j)]

theorem rewire_gates (x : J → ℤ) (f : I → J) (v : List ℤ)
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
    (x : J → ℤ) (i : V) :
    (relabel P f g).eval x i = P.eval (x ∘ f) (g i) := by
  simp only [relabel,Straight.Add.eval]
  rw [rewire_gates _ _ _ _ (by simp)]
  exact read_rewire x f _ (by rw [step_length];simp) _

def indexed (P : MM a b c) [DecidableEq P.W] : MM a b c :=
  let wire (i : P.W) : Fin P.wires.entries.length :=
    ⟨P.wires.entries.idxOf i,List.idxOf_lt_length_iff.mpr (P.wires.covers i)⟩
  ⟨Fin P.wires.entries.length,Schedule.fin _,List.nodup_finRange _,
    relabel P.x id P.wires.entries.get,relabel P.y id P.wires.entries.get,
    relabel P.z wire id⟩

theorem indexed_correct {P : MM a b c} [DecidableEq P.W] (ok : P.Correct) :
    (indexed P).Correct := by
  intro x y i
  rw [← ok]
  simp only [Bilinear.calcZ,indexed,eval_relabel]
  apply congrArg (fun z => P.z.eval z i)
  funext j
  simp only [Function.comp_apply]
  simp only [Function.comp_id,List.get_eq_getElem,List.getElem_idxOf]

theorem indexed_work (P : MM a b c) [DecidableEq P.W] : (indexed P).work = P.work := by
  simp [Bilinear.work,indexed,relabel,Bilinear.products,Schedule.size,Schedule.fin]

end ThinMatmul.WordRAM
