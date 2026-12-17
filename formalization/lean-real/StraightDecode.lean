import StraightRight
namespace ThinMatmul.Straight
open Panel DisjointRecovery Universal ScanCircuit
variable {n Q s : Nat} (B : Batch Q s n)

def table (v : Input (Fin (keys B).length)) :=
  (List.finRange (keys B).length).map (fun j => ((keys B).get j,v j))

def answer (v : Input (Fin (keys B).length)) (o : columns Q s n) :=
  let h := pick (short B) B.enough o.1
  fromTable (long B) (short B) B.C (table B v)
    h (pick B.ss B.room o.2.2) (selectRow B.alpha B.z B.ps (B.C h) o.2.1)

theorem numbered {I J : Type} (l : List I) (x : Fin l.length → J) (g : I → J)
    (e : ∀ j, x j = g (l.get j)) :
    ((List.finRange l.length).map (fun j => (l.get j,x j))) = l.map (fun i => (i,g i)) := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp [e]

theorem calc_batch (x : Fin Q → Fin s → Fin s → Int)
    (y : Fin Q → Fin s → Fin n → Int) (o : columns Q s n) :
    answer B (fun i => left B (fun j => x j.1 j.2.1 j.2.2) i *
      right B (fun j => y j.1 j.2.1 j.2.2) i) o = B.run multiply x y o.1 o.2.1 o.2.2 := by
  let v := fun i => left B (fun j => x j.1 j.2.1 j.2.2) i *
      right B (fun j => y j.1 j.2.1 j.2.2) i
  have e : table B v = B.table multiply x y := by
    refine numbered (keys B) v (multiplyAt (long B) (short B) B.ss B.C multiply
      (B.left x) (B.right y)) ?_
    intro i
    unfold v left right
    rcases (keys B).get i with ⟨k,_|⟨_,_,_⟩⟩ <;> rfl
  change answer B v o = _
  unfold answer
  rw [e]
  rfl

theorem lookup_value {I J A : Type} [DecidableEq J] {r : Bank A}
    (l : List I) (k : I → J) (x : A → I → Int)
    (z : r (fun _ => 0)) (h : Available r x) (j : J) :
    r (fun a => lookup j 0 (l.map fun i => (k i,x a i))) := by
  induction l with
  | nil => exact z
  | cons i l ih =>
    simp only [List.map_cons,lookup]
    split
    · exact h i
    exact ih

abbrev BSlot := Slot B.d (Fin B.p) (BWord B)
local instance : DecidableEq (BSlot B) :=
  inferInstanceAs (DecidableEq (BRow B ⊕ BWord B × BWord B × BPos B))

def value (v : Input (Fin (keys B).length)) (k : BLabel B) (j : BSlot B) :=
  lookup (k,j) 0 (table B v)

def main (v : Input (Fin (keys B).length)) (k : BLabel B) (j : BRow B) := value B v k (.inl j)

def sub (v : Input (Fin (keys B).length)) (k : BLabel B) :=
  Transpose.scatter (target B.C) (value B v k) (slots (long B) (short B) B.C)

def formAt (j : Fin Q) (k : Fin n) :=
  recover (short B) (pick (short B) B.enough j) (pick B.ss B.room k)

abbrev fee (j : Fin Q) (k : Fin n) :=
  (formAt B j k).cost + (reads (formAt B j k)).length

theorem answer_cost (g : B.Ready) : Can (2000000006*(Q*s*s)) (answer B) := by
  intro A r x z h
  have input : ∀ k j, r (fun a => value B (x a) k j) :=
    fun i j => lookup_value (List.finRange (keys B).length) (keys B).get x z h (i,j)
  have m := front B.alpha B.nd g.large (ready_d g).1 (store B) (ready_d g).2 B.z
    (fun a => main B (x a)) z (fun _ _ _ => input _ _)
  let sl := slots (long B) (short B) B.C
  refine Spent.relax (n:=1000000000*(store B).length*B.alpha.size^B.d +
    ((store B).length*sl.length+B.recoveryCost)) ?_ ?_
  · refine m.seq ?_
    intro q rq front₀
    have sc := Spent.each (r:=q) (n:=sl.length) (store B)
      (fun i u => Available u (fun a => sub B (x a) i))
      (fun _ _ _ up old t => up (old t))
      (fun i _ s qs => scatter_ok sl _ (fun a => value B (x a) i)
        (qs (rq z)) (fun _ _ => qs (rq (input i _))))
    refine sc.seq ?_
    intro u qu corrections
    let request := fun j r k (q : Bank A) => q (fun a => answer B (x a) (j,r,k))
    have one : ∀ j r k v, Contains u v → Spent v (fee B j k) (request j r k) := by
      intro j i k v uv
      let key := pick (short B) B.enough j
      let row := selectRow B.alpha B.z B.ps (B.C key) i
      let Y := fun a t => readBack (long B) (short B) B.C (table B (x a)) t key row
      refine signed Y (uv (qu (rq z))) (formAt B j k) ?_
      intro t ht w vw
      have mem := (only_iff _ _).mp (recovery_in_storage B.alpha (short B) key _
        (B.sep.2.1 (pick B.ss B.room k) (List.getElem_mem _))) t ht
      have mr : row ∈ storage B.alpha B.d := storage_covers _ _ (.inl (by
        unfold row selectRow
        rw [free_clip]
        have := B.half key
        omega))
      have eq (a : A) : Y a t =
          marginal (long B) (main B (x a) t) row - sub B (x a) t (some (key,row)) := by
        unfold Y readBack marginal fiber sub
        rw [scatter_corrections (long B) (short B) B.C _ (indices_nodup _ B.nd _)
          key (indices_cover ..)]
        unfold row selectRow
        rw [free_clip]
        rfl
      simp only [eq]
      exact Spent.sub (vw (uv (qu (front₀ t mem row mr)))) (vw (uv (corrections t mem _)))
    let cols := fun j i w => ∀ k : Fin n, request j i k w
    let rows := fun j w => ∀ i : Fin s, cols j i w
    refine Spent.post (P:=fun w => ∀ j ∈ List.finRange Q, rows j w) ?_
      (fun _ _ p i => p _ (List.mem_finRange i.1) i.2.1 i.2.2)
    refine Spent.many (List.finRange Q) (fun j => s*((List.finRange n).map (fee B j)).sum)
      rows (fun _ _ _ up old i k => up (old i k)) ?_
    intro j _ w uw
    refine Spent.relax (n:=(List.finRange s).length*((List.finRange n).map (fee B j)).sum) ?_ (by rw [List.length_finRange]; exact Nat.le_refl _)
    refine Spent.post (P:=fun v => ∀ i ∈ List.finRange s, cols j i v) ?_
      (fun _ _ old i => old _ (List.mem_finRange i))
    refine Spent.each _ _ (fun _ _ _ p old k => p (old k)) ?_
    intro i _ v wv
    exact (Spent.many (List.finRange n) (fee B j) (request j i)
      (fun _ _ _ p old => p old) (fun k _ _ vp => one j i k _ (uw.trans (wv.trans vp)))).post
      (fun _ _ old k => old _ (List.mem_finRange k))
  rw [g.full]
  have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 1000000000 g.storage_length.2)
  have p : (store B).length*sl.length ≤ 4*(Q*s*s) := by
    have h := g.products
    rw [Batch.cost,wires_size] at h
    exact h
  have w := g.recovery
  unfold store at *
  grind

end ThinMatmul.Straight
