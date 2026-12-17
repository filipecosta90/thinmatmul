import ThinMatmul.PanelBlocks

/-!
# From digit layouts to ordinary finite square matrices

For a balanced mask, the row and column projections together enumerate
each pair in the square exactly once. The choice of ordering of the
digit alphabet need not be numeric.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery ThinMatmul.WeightedRows Lean.Grind
universe u
variable {I D : Type} {U : Type u} {d s : Nat}

/-- A list of distinct elements occupying all available positions
    is a reordering of the target enumeration. -/
theorem onto [DecidableEq I] (l r : List I) (nd : l.Nodup)
    (sub : l ⊆ r) (len : l.length = r.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    have hr : r = [] := by simpa using len.symm
    simp [hr]
  | cons i l ih =>
    obtain ⟨hi,nt⟩ := List.nodup_cons.mp nd
    have hr : i ∈ r := sub (by simp)
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨hr, ih _ nt ?_ ?_⟩
    · intro j hj
      have ne : j ≠ i := by intro e; exact hi (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (sub (by simp [hj]))
    · rw [List.length_erase_of_mem hr, ← len]
      simp

theorem total_perm [IntModule U] {l r : List I} (f : I → U) (e : l.Perm r) :
    total l f = total r f := by
  induction e with
  | nil => rfl
  | cons i _ ih => simp only [total_cons, ih]
  | swap i j l => simp only [total_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem total_append [IntModule U] (l r : List I) (f : I → U) :
    total (l ++ r) f = total l f + total r f := by
  induction l with
  | nil => simp [AddCommMonoid.zero_add]
  | cons i l ih => simp only [List.cons_append,total_cons,ih]; grind

theorem total_map [IntModule U] {J : Type} (l : List I) (f : I → J) (g : J → U) :
    total (l.map f) g = total l (fun i => g (f i)) := by simp [total,Function.comp_def]

theorem total_pairs [IntModule U] (l : List I) (r : List I) (f : I × I → U) :
    total (l.flatMap (fun i => r.map (i, ·))) f =
      total l (fun i => total r (fun j => f (i,j))) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.flatMap_cons, total_append,total_map,total_cons,ih]

def rank [DecidableEq I] (pos : 0 < s) (l : List I) (i : I) : Fin s :=
  if h : l.idxOf i < s then ⟨l.idxOf i,h⟩ else ⟨0,pos⟩

theorem rank_val [DecidableEq I] (pos : 0 < s) (l : List I) (len : l.length = s)
    (i : I) (hi : i ∈ l) : (rank pos l i).val = l.idxOf i := by
  have h : l.idxOf i < s := by rw [← len]; exact List.idxOf_lt_length_of_mem hi
  simp [rank, h]

theorem rank_inj [DecidableEq I] (pos : 0 < s) (l : List I) (len : l.length = s)
    (i j : I) (hi : i ∈ l) (hj : j ∈ l) (e : rank pos l i = rank pos l j) :
    i = j := by
  have h := congrArg Fin.val e
  rw [rank_val pos l len i hi, rank_val pos l len j hj] at h
  have a := List.idxOf_lt_length_of_mem hi
  have b := List.idxOf_lt_length_of_mem hj
  exact (List.getElem_idxOf a).symm.trans
    ((show l[l.idxOf i] = l[l.idxOf j] by simp [h]).trans (List.getElem_idxOf b))

theorem rank_get [DecidableEq I] (pos : 0 < s) (l : List I) (len : l.length = s)
    (nd : l.Nodup) (i : Fin s) :
    rank pos l (l[i.val]'(by rw [len]; exact i.isLt)) = i := by
  apply Fin.ext
  rw [rank_val pos l len _ (List.getElem_mem _)]
  exact nd.getElem_inj.mp (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem _)))

variable [DecidableEq D] (alpha : Schedule D) (z : D) (pos : 0 < s)

def position (F : Mask d) (k : Key d D) : Fin s :=
  rank pos (words alpha.entries (d/2)) (coord (compl F) (fun i => (k i).getD z))

theorem position_clip (F : Mask d) (x : Word d D) :
    position alpha z pos F (clip F x) =
      rank pos (words alpha.entries (d/2)) (coord (compl F) x) := by
  unfold position
  apply congrArg
  rw [coord_eq]
  intro i hi
  cases h : F i
  · simp [clip,h]
  · simp [compl,h] at hi

theorem position_eq (size : s = alpha.size ^ (d/2)) (F : Mask d) (half : 2*card F = d)
    (x y : Word d D) :
    position alpha z pos F (clip F x) = position alpha z pos F (clip F y) ↔
      clip F x = clip F y := by
  constructor
  · intro he
    rw [position_clip,position_clip] at he
    have hw : ∀ a : Word d D, coord (compl F) a ∈ words alpha.entries (d/2) := by
      intro a
      apply (mem_words ..).mpr
      have := card_compl F
      exact ⟨by rw [coord_len]; omega, fun i _ => alpha.covers i⟩
    have len : (words alpha.entries (d/2)).length = s := (word_length ..).trans size.symm
    have h := rank_inj pos _ len _ _ (hw x) (hw y) he
    rw [clip_eq]
    intro i hi
    exact (coord_eq ..).mp h i (by simp [compl,hi])
  · intro eq; rw [eq]

def pairIndex (C : Mask d) (x : Word d D) : Fin s × Fin s :=
  (position alpha z pos C (clip C x),
    position alpha z pos (compl C) (clip (compl C) x))

theorem pair_inj (size : s = alpha.size ^ (d/2)) (C : Mask d) (half : 2*card C = d)
    (x y : Word d D) (he : pairIndex alpha z pos C x = pairIndex alpha z pos C y) :
    x = y := by
  have hc : 2 * card (compl C) = d := by have := card_compl C; omega
  obtain ⟨a,b⟩ := Prod.mk.inj he
  have hrow := (position_eq alpha z pos size C half x y).mp a
  have hcol := (position_eq alpha z pos size (compl C) hc x y).mp b
  funext i
  cases h : C i
  · exact (clip_eq ..).mp hrow i h
  · exact (clip_eq ..).mp hcol i (by simp [compl,h])

theorem pair_perm (nd : alpha.entries.Nodup) (size : s = alpha.size ^ (d/2))
    (C : Mask d) (half : 2*card C = d) :
    ((indices alpha d).map (pairIndex alpha z pos C)).Perm
      ((Schedule.fin s).pair (Schedule.fin s)).entries := by
  apply onto
  · rw [List.Nodup,List.pairwise_map]
    exact (indices_nodup alpha nd d).imp fun a he => a (pair_inj alpha z pos size C half _ _ he)
  · exact fun _ _ => Schedule.covers _ _
  · rw [List.length_map, indices_size]
    change _ = Schedule.size _
    rw [Schedule.size_pair,Schedule.size_fin,size, ← Nat.pow_add]
    congr 1
    omega

def selectRow (C : Mask d) (r : Fin s) : Key d D :=
  let x := (indices alpha d).find? (fun x => decide ((pairIndex alpha z pos C x).1 = r))
  clip C (x.getD (fun _ => z))

theorem selectRow_eq (nd : alpha.entries.Nodup) (size : s = alpha.size ^ (d/2))
    (C : Mask d) (half : 2*card C = d) (r : Fin s) (x : Word d D) :
    clip C x = selectRow alpha z pos C r ↔ (pairIndex alpha z pos C x).1 = r := by
  have h : (r,r) ∈ (indices alpha d).map (pairIndex alpha z pos C) :=
    (pair_perm alpha z pos nd size C half).symm.subset (Schedule.covers _ _)
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
  unfold selectRow
  dsimp only
  cases e : (indices alpha d).find? _ with
  | none =>
    have h0 := List.find?_eq_none.mp e y hy
    simp [eq] at h0
  | some v =>
    have a := List.find?_some e
    have av : (pairIndex alpha z pos C v).1 = r := of_decide_eq_true a
    change clip C x = clip C v ↔ _
    rw [← av]
    exact (position_eq alpha z pos size C half x v).symm

end ThinMatmul.Panel
