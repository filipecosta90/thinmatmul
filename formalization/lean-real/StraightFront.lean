import StraightMarginal

namespace ThinMatmul.Straight
open Panel DisjointRecovery ScanCircuit
variable {A D I : Type} [DecidableEq D] [DecidableEq I] {d : Nat} {r : Bank A}
    (α : Schedule D) (nd : α.entries.Nodup) (large : 16^8 ≤ α.size)
    (hd : 0 < d) (l : List I) (many : d ≤ l.length)

include nd large hd many in
theorem front (d₀ : D) (x : A → I → Word d D → Int)
    (z : r (fun _ => 0)) (h : ∀ i ∈ l, Available r (fun a => x a i)) :
    Spent r (1000000000*l.length*α.size^d)
      (fun s => ∀ i ∈ l, ∀ k ∈ storage α d,
        s (fun a => marginal (indices α d) (x a i) k)) := by
  have w := rows α nd large hd many A r (fun a v => x a (l.get v.1) v.2)
    z (fun v => h _ (List.get_mem ..) v.2)
  refine w.post ?_
  intro s up e i hi k hk
  by_cases yes : k ∈ extra α d
  · have q := e (number l i hi,k)
    simp only [markedRows,get_number,ite_eq_left yes] at q
    exact q
  obtain ⟨u,_,eq⟩ := List.mem_map.mp ((List.mem_append.mp hk).resolve_right yes)
  have t : ∃ u : Word d D, k = fun j => some (u j) := ⟨_,eq.symm⟩
  simp only [← all_fixed α nd d₀ _ _ t]
  exact up (h _ hi _)

include nd large hd many in
theorem back (x : A → I → Key d D → Int) (z : r (fun _ => 0))
    (h : ∀ i ∈ l, ∀ k ∈ extra α d, r (fun a => x a i k)) :
    Spent r (3000000001*l.length*α.size^d)
      (fun s => ∀ i ∈ l, ∀ j, s (fun a => dual α (x a i) j)) := by
  let w := fun a (p : Fin l.length × Key d D) =>
    if p.2 ∈ extra α d then x a (l.get p.1) p.2 else 0
  have avail : Available r w := by
    intro p
    simp only [w]
    split
    · exact h _ (List.get_mem ..) _ (by assumption)
    exact z
  refine (dual_rows α nd large hd many A r w z avail).post ?_
  intro s _ e i hi j
  have eq (a : A) : dual α (fun k => w a (number l i hi,k)) j = dual α (x a i) j := by
    apply total_congr
    intro k hk
    simp only [w,get_number,ite_eq_left hk]
  exact (funext eq) ▸ e (number l i hi,j)

section
variable {n Q s : Nat} (B : Batch Q s n)
abbrev source (Q s : Nat) := Fin Q × Fin s × Fin s
abbrev columns (Q s n : Nat) := Fin Q × Fin s × Fin n
abbrev keys := wires B.alpha (indices B.alpha B.d) (indices B.alpha B.t) B.C
abbrev short := indices B.alpha B.t
abbrev long := indices B.alpha B.d
abbrev store := storage B.alpha B.t
abbrev BWord := Word B.t (Fin B.p)
abbrev BRow := Word B.d (Fin B.p)
abbrev BLabel := Key B.t (Fin B.p)
abbrev BPos := Key B.d (Fin B.p)

def array (x : Input (source Q s)) :=
  storedArray (short B) (B.left (fun i j k => x (i,j,k)))

def routing (y : Input (columns Q s n)) :=
  route (short B) B.ss (B.right (fun i j k => y (i,j,k)))

def xVal (x : Input (source Q s)) : Panel.Wire B.t B.d (Fin B.p) → Int
  | (k,.inl i) => array B x k i
  | (k,.inr (_,_,v)) => marginal (long B) (array B x k) v

def yVal (y : Input (columns Q s n)) : Panel.Wire B.t B.d (Fin B.p) → Int
  | (k,.inl i) => total (short B) (fun h => routing B y k h (clip (compl (B.C h)) i))
  | (k,.inr (_,h,v)) => routing B y k h (hide (compl (B.C h)) v)

def left (x : Input (source Q s)) (i : Fin (keys B).length) := xVal B x ((keys B).get i)
def right (y : Input (columns Q s n)) (i : Fin (keys B).length) := yVal B y ((keys B).get i)

theorem key_mem (i : Fin (keys B).length) :
    ((keys B).get i).1 ∈ store B ∧ ((keys B).get i).2 ∈ slots (long B) (short B) B.C := by
  obtain ⟨k,h,m⟩ := List.mem_flatMap.mp (List.get_mem (keys B) i)
  obtain ⟨q,m,e⟩ := List.mem_map.mp m
  rw [← e]
  exact ⟨h,m⟩

theorem ready_d {B : Batch Q s n} (h : B.Ready) : 0 < B.d ∧ B.d ≤ (store B).length :=
  ⟨by have := h.size;have := h.width;omega,Nat.le_trans h.dims.2.1 h.storage_length.1⟩

theorem left_cost (g : B.Ready) : Can (3000000000*(Q*s*s)) (left B) := by
  intro A r x z h
  have shortCount : B.t ≤ (long B).length := by
    rw [long,indices_size,g.full]
    exact g.dims.1
  have step := front B.alpha B.nd g.large B.sep.1 (long B) shortCount B.z
    (fun a i t => B.left (fun j k m => x a (j,k,m)) t i) z (fun _ _ _ => h _)
  have main := step.seq (m:=1000000000*(store B).length*B.alpha.size^B.d)
    (Q:=fun s => ∀ i ∈ keys B, s (fun a => xVal B (x a) i)) (by
      intro u up ent
      have next := front B.alpha B.nd g.large (ready_d g).1 (store B) (ready_d g).2 B.z
        (fun a => array B (x a)) (up z) (fun k hk i => ent i (indices_cover ..) k hk)
      refine next.post ?_
      intro v keep p i hi
      obtain ⟨k,hk,m⟩ := List.mem_flatMap.mp hi
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      cases q with
      | inl i => exact keep (ent i (indices_cover ..) k hk)
      | inr q =>
        obtain ⟨j,l,q⟩ := q
        have em : q ∈ storage B.alpha B.d := by
          rcases List.mem_append.mp hq with e|e
          · simp at e
          obtain ⟨j',_,hj⟩ := List.mem_flatMap.mp e
          obtain ⟨l',hl,hg⟩ := List.mem_flatMap.mp hj
          obtain ⟨q',mem,eq⟩ := List.mem_map.mp hg
          obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj eq) |>.imp_right Prod.mk.inj
          exact storage_covers B.alpha _ (.inl (groups_stored _ _ _
            (g.far j' l' (of_decide_eq_true (List.mem_filter.mp hl).2)) q' mem))
        exact p _ hk _ em)
  refine (main.post (Q:=fun u => Available u (fun a => left B (x a)))
    (fun _ _ ok i => ok _ (List.get_mem (keys B) i))).relax ?_
  rw [long,indices_size,g.full,← B.many]
  have a := Nat.mul_le_mul_right (s*s) (Nat.mul_le_mul_left 1000000000 g.storage_length.2)
  unfold store
  grind

end
end ThinMatmul.Straight
