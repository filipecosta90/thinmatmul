import RamVerify

/-! Executable search over all finite signed root templates. The
proofs of completeness renumber arbitrary wire sets and clip all
references past the end of the relevant bank to zero. The search
is finite, with no claim of polynomial running time. -/
namespace ThinMatmul.WordRAM
open Straight
variable {a b c n m : ℕ} {I J O V : Type}

def wires (s : Schedule I) (n : ℕ) : List (Wire I) :=
  none :: (s.entries.map (fun i => some (.inl i)) ++
    (List.range n).map (fun j => some (.inr j)))

theorem in_wires (s : Schedule J) (f : I → J) (w : Wire I) (le : m ≤ n) :
    rewire f m w ∈ wires s n := by
  rcases w with _ | (i|j)
  · simp [rewire,wires]
  · rw [rewire,wires,List.mem_cons]
    exact Or.inr (List.mem_append_left _ (List.mem_map.mpr ⟨_,s.covers (f i),rfl⟩))
  rw [rewire,wires,List.mem_cons]
  split
  · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr
      ⟨j,List.mem_range.mpr (by omega),rfl⟩))
  · exact Or.inl rfl

def gates (s : Schedule I) (n : ℕ) : List (Gate I) :=
  [false,true].flatMap fun sign =>
    (wires s n).flatMap fun x => (wires s n).map fun y => (sign,x,y)

def strings (xs : List I) : ℕ → List (List I)
  | 0 => [[]]
  | n+1 => [] :: xs.flatMap (fun i => (strings xs n).map (i :: ·))

theorem in_strings {xs v : List I} (small : v.length ≤ n) (good : ∀ x ∈ v, x ∈ xs) :
    v ∈ strings xs n := by
  induction n generalizing v with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    simp [this,strings]
  | succ n ih =>
    cases v with
    | nil => simp [strings]
    | cons x v =>
      rw [strings,List.mem_cons]
      exact Or.inr (List.mem_flatMap.mpr ⟨x,good x (by simp),List.mem_map.mpr
        ⟨v,ih (Nat.le_of_succ_le_succ small) (fun y hy => good y (List.mem_cons_of_mem _ hy)),rfl⟩⟩)

def settings [DecidableEq I] (ws : List (Wire J)) : List I → List (I → Wire J)
  | [] => [fun _ => none]
  | i::is => (settings ws is).flatMap fun v => ws.map fun w j => if j=i then w else v j

theorem on_settings [DecidableEq I] (ws : List (Wire J)) (x : I → Wire J)
    (ok : ∀ i, x i ∈ ws) (L : List I) :
    ∃ y ∈ settings ws L, ∀ i ∈ L, y i = x i := by
  induction L with
  | nil => exact ⟨_,List.mem_singleton_self _,by simp⟩
  | cons i L ih =>
    obtain ⟨y,hy,z⟩ := ih
    refine ⟨fun j => if j=i then x i else y j,List.mem_flatMap.mpr
      ⟨_,hy,List.mem_map.mpr ⟨_,ok i,rfl⟩⟩,?_⟩
    intro j hj
    dsimp only
    split
    · next h => rw [h]
    · next h => exact z j ((List.mem_cons.mp hj).resolve_left h)

def legs [DecidableEq O] (s : Schedule I) (t : Schedule O) (n : ℕ) :
    List (Straight.Add I O) :=
  (strings (gates s n) n).flatMap fun fs =>
    (settings (wires s n) t.entries).map fun out => ⟨fs,out⟩

theorem in_legs [DecidableEq V] (s : Schedule J) (t : Schedule V)
    (P : Straight.Add I O) (f : I → J) (g : V → O) (small : P.gates.length ≤ n) :
    relabel P f g ∈ legs s t n := by
  let q := relabel P f g
  obtain ⟨v,hv,eq⟩ := on_settings (wires s n) q.out
    (fun _ => in_wires s f _ small) t.entries
  have z : v = q.out := funext fun i => eq i (t.covers i)
  rw [z] at hv
  refine List.mem_flatMap.mpr ⟨q.gates,in_strings (by simp [q,relabel,small]) ?_,
    List.mem_map.mpr ⟨_,hv,rfl⟩⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  exact List.mem_flatMap.mpr ⟨i.1,by cases i.1 <;> simp,List.mem_flatMap.mpr
    ⟨_,in_wires s f i.2.1 small,List.mem_map.mpr ⟨_,in_wires s f i.2.2 small,rfl⟩⟩⟩

structure Bundle (a b c : ℕ) where
  k : ℕ
  x : Straight.Add (Grid a b) (Fin k)
  y : Straight.Add (Grid b c) (Fin k)
  z : Straight.Add (Fin k) (Grid a c)

def Bundle.template (u : Bundle a b c) : MM a b c :=
  ⟨Fin u.k,Schedule.fin _,List.nodup_finRange _,u.x,u.y,u.z⟩

def choices (a b c n : ℕ) : List (Bundle a b c) :=
  (List.range (n+1)).flatMap fun k =>
  (legs (row a b) (Schedule.fin k) n).flatMap fun x =>
  (legs (row b c) (Schedule.fin k) n).flatMap fun y =>
  (legs (Schedule.fin k) (row a c) n).map fun z => ⟨k,x,y,z⟩

theorem choices_complete {P : MM a b c} (small : P.work ≤ n) (ok : P.Correct) :
    ∃ v ∈ choices a b c n, verify v.template n := by
  classical
  let w := P.wires.entries
  let z := fun i : P.W => (⟨w.idxOf i,List.idxOf_lt_length_iff.mpr (P.wires.covers i)⟩ : Fin w.length)
  let u : Bundle a b c :=
    ⟨w.length,relabel P.x id w.get,relabel P.y id w.get,relabel P.z z id⟩
  have eq : u.template = indexed P := rfl
  refine ⟨u,?_,(verify_iff ..).mpr ?_⟩
  · unfold Bilinear.work Bilinear.products Schedule.size at small
    exact List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (by unfold w;omega),
      List.mem_flatMap.mpr ⟨u.x,in_legs _ _ P.x id w.get (by omega),
      List.mem_flatMap.mpr ⟨u.y,in_legs _ _ P.y id w.get (by omega),
      List.mem_map.mpr ⟨u.z,in_legs _ _ P.z z id (by omega),rfl⟩⟩⟩⟩
  · rw [eq,indexed_work]
    exact ⟨small,indexed_correct ok⟩

def search (a b c n : ℕ) := (choices a b c n).find? (fun u => verify u.template n)

theorem search_correct {P : MM a b c} (small : P.work ≤ n) (ok : P.Correct) :
    ∃ u, search a b c n = some u ∧ u.template.work ≤ n ∧ u.template.Correct := by
  obtain ⟨v,hv,h⟩ := choices_complete small ok
  cases eq : search a b c n with
  | none =>
    unfold search at eq
    have r := List.find?_eq_none.mp eq v hv
    simp [h] at r
  | some u =>
    unfold search at eq
    have h := List.find?_some eq
    exact ⟨u,rfl,(verify_iff ..).mp h⟩

end ThinMatmul.WordRAM
