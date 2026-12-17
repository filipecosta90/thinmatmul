import ThinMatmul.MultiPorts

/-!
# Restoring independent copies

The reserved coordinate is a diagonal tensor. Its first input splits
into independent blocks, each transformed by exactly the same first
map. Copies and product wires both use row-major indexing.
-/

namespace ThinMatmul.MultiTerminal
open Lean.Grind ThinMatmul.MultiTensor ThinMatmul.ScanCircuit ThinMatmul.PackedDigit
open ThinMatmul.Copies (XIndex YIndex combine major minor)
universe u
variable {K : Type u} [CommRing K] {d b k t : Nat}

theorem width_pos (i : Fin (t*d)) : 0 < d := by
  by_cases h : 0 < d
  · exact h
  have := i.isLt
  simp [show d = 0 by omega] at this

def split (x : YIndex (t*d) b k) : Fin t × YIndex d b k :=
  (major (width_pos x.1) x.1,minor (width_pos x.1) x.1,x.2)

theorem split_combine (u : Fin t) (x : YIndex d b k) :
    split (combine u x.1,x.2) = (u,x) := by
  have hd : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) x.1.isLt
  simp [split,major,minor,combine,Nat.mul_comm u.val d,
    Nat.mul_add_div hd,Nat.div_eq_of_lt x.1.isLt,Nat.mod_eq_of_lt x.1.isLt]

theorem split_iff (x y : Fin (t*d)) :
    x = y ↔ major (width_pos x) x = major (width_pos y) y ∧
      minor (width_pos x) x = minor (width_pos y) y := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · intro h
    have e : combine (major (width_pos x) x) (minor (width_pos x) x) =
        combine (major (width_pos y) y) (minor (width_pos y) y) := by
      rw [h.1,h.2]
    simpa only [Copies.join_split] using e

def blocks (K : Type u) [CommRing K] (t d b k : Nat) :=
  (diag K (List.finRange t)).prod (copies K d b k)

theorem blocks_nd (K : Type u) [CommRing K] (t d b k : Nat) :
    (blocks K t d b k).Distinct :=
  Tensor.Distinct.prod
    ⟨List.nodup_finRange _,List.nodup_finRange _,List.nodup_finRange _⟩
    ⟨schedule_nd ..,schedule_nd ..,schedule_nd ..⟩

theorem blocks_coeff (x : XIndex (t*d) b) (y z : YIndex (t*d) b k) :
    (blocks K t d b k).coeff (split x) (split y) (split z) = entry x y z := by
  change (delta (split x).1 (split y).1 * delta (split x).1 (split z).1)
    * entry (split x).2 (split y).2 (split z).2 = _
  simp only [entry_eq,split_iff x.1 y.1,split_iff y.1 z.1,split,delta]
  grind

theorem split_mem (x : YIndex (t*d) b k) :
    split x ∈ cross (List.finRange t) (Copies.schedule d b k).entries :=
  mem_pair (List.mem_finRange _) (Schedule.covers _ _)

def unblock (t d b k : Nat) : Restriction (blocks K t d b k) (copies K (t*d) b k) := by
  let A := blocks K t d b k
  let B := copies K (t*d) b k
  letI : DecidableEq A.X := (inferInstance : DecidableEq (Fin t × XIndex d b))
  letI : DecidableEq A.Y := (inferInstance : DecidableEq (Fin t × YIndex d b k))
  letI : DecidableEq A.Z := (inferInstance : DecidableEq (Fin t × YIndex d b k))
  exact ⟨route A B split split split,route_valid (A := A) (B := B)
    (blocks_nd ..) split split split (fun x _ => split_mem x) (fun y _ => split_mem y)
    (fun z _ => split_mem z) (fun x _ y _ z _ => blocks_coeff x y z)⟩

def repeatCopies (t : Nat) (R : Rank (copies K d b k)) : Rank (copies K (t*d) b k) :=
  ((Rank.direct (List.finRange t) (List.nodup_finRange _)).prod R).restrict
    (unblock t d b k)

theorem repeat_terms (t : Nat) (R : Rank (copies K d b k)) :
    (repeatCopies t R).terms = t * R.terms := by
  exact (Rank.terms_prod (Rank.direct (List.finRange t) (List.nodup_finRange _)) R).trans
    (congrArg (· * R.terms) List.length_finRange)

def repeated (t : Nat) (R : Rank (copies K d b k)) (u : Fin t) (w : Fin R.terms) :
    Fin (repeatCopies t R).terms :=
  Fin.cast (repeat_terms t R).symm (combine u w)

theorem cross_get {I J : Type} (l : List I) (m : List J) {i j : Nat}
    (hi : i < l.length) (hj : j < m.length)
    (h : i*m.length+j < (cross l m).length) :
    (cross l m)[i*m.length+j] = (l[i],m[j]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hc : cross (x::l) m = m.map (Prod.mk x) ++ cross l m := rfl
    simp only [hc] at h ⊢
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add] at h ⊢
      rw [List.getElem_append_left (by simpa using hj),List.getElem_map]
      rfl
    | succ i =>
      rw [List.getElem_append_right (by simp [Nat.succ_mul]; omega)]
      have eq : (i+1)*m.length+j-(m.map (Prod.mk x)).length = i*m.length+j := by
        rw [Nat.succ_mul,List.length_map]
        omega
      simp only [eq,List.getElem_cons_succ]
      exact ih (by simpa using hi) _

theorem repeat_get (R : Rank (copies K d b k)) (u : Fin t) (w : Fin R.terms) :
    (repeatCopies t R).wires.get (repeated t R u w) =
    (u,R.wires.get w) := by
  have hu : u.val < (List.finRange t).length := by simp
  have hw : w.val < R.wires.length := w.isLt
  have h : u.val*R.wires.length+w.val < (cross (List.finRange t) R.wires).length :=
    (repeated t R u w).isLt
  exact (cross_get _ _ hu hw h).trans (by rw [List.getElem_finRange]; rfl)

theorem reverse_pick {I : Type} [DecidableEq I] (l : List I) (nd : l.Nodup)
    (i : I) (hi : i ∈ l) (f : I → K) :
    sumOn l (fun j => f j * delta j i) = f i := by
  refine Eq.trans ?_ (pick l nd i hi f)
  apply congr_sum
  intro j _
  by_cases h : i = j <;> simp [delta,h,Ne.symm,CommSemiring.mul_comm]

theorem prod_left {A B : Tensor K} (r : Rank A) (s : Rank B) (i : A.X) (j : B.X)
    (a : r.Wire) (b : s.Wire) (ha : a ∈ r.wires) (hb : b ∈ s.wires) :
    (r.prod s).formula.maps.left (i,j) (a,b) =
    r.formula.maps.left i a * s.formula.maps.left j b := by
  letI := r.eq
  letI := s.eq
  exact reverse_pick _ (cross_nodup r.distinct s.distinct) (a,b) (mem_pair ha hb)
    (fun w => r.formula.maps.left i w.1 * s.formula.maps.left j w.2)

theorem repeat_coeff (R : Rank (copies K d b k)) (u v : Fin t)
    (w : Fin R.terms) (i : XIndex d b) :
    (repeatCopies t R).formula.maps.left (combine v i.1,i.2)
      ((repeatCopies t R).wires.get (repeated t R u w)) =
    delta v u * R.formula.maps.left i (R.wires.get w) := by
  rw [repeat_get]
  let A := Rank.direct (K := K) (List.finRange t) (List.nodup_finRange _)
  let f : (Fin t × XIndex d b) → K :=
    fun j => (A.prod R).formula.maps.left j (u,R.wires.get w)
  refine Eq.trans (pick (I := Fin t × XIndex d b) _ ((blocks_nd K t d b k).1)
    (split (combine v i.1,i.2)) (split_mem _) f) ?_
  rw [split_combine]
  exact prod_left A R v i u _ (List.mem_finRange _) (List.get_mem _ _)

theorem repeat_first (R : Rank (copies K d b k)) (x : XIndex (t*d) b → K)
    (u : Fin t) (w : Fin R.terms) :
    first (repeatCopies t R) x (repeated t R u w) =
      first R (fun i => x (combine u i.1,i.2)) w := by
  unfold first
  change sumOn (Copies.schedule (t*d) b b).entries _ =
      sumOn (Copies.schedule d b b).entries _
  rw [schedule_sum, schedule_sum, ← Copies.sum_blocks]
  have H (v : Fin t) (g : Fin d) (i j : Fin b) := repeat_coeff R u v w (g,i,j)
  simp only [H,Semiring.mul_assoc,sumOn_mul]
  have swap (v : Fin t) : (delta v u : K) = delta u v := by simp [delta,eq_comm]
  simp only [swap]
  exact pick _ (List.nodup_finRange _) u (List.mem_finRange _) (fun v =>
    sumOn (List.finRange d) (fun g => sumOn (List.finRange b) (fun i =>
      sumOn (List.finRange b) (fun j =>
        R.formula.maps.left (g,i,j) (R.wires.get w) * x (combine v g,i,j)))))

end ThinMatmul.MultiTerminal
