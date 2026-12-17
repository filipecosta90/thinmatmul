import ThinMatmul.PanelTable
import ThinMatmul.PanelMasks

/-!
# Filling both digit families

Greedy deletion constructs the recovery masks and, at 512 times the
digit length, enough distinct layout masks for all blocks.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery ThinMatmul.Universal Lean.Grind
universe u v w
variable {m t d : Nat} {D I J : Type}

def assign [DecidableEq I] (hs : List I) (cover : ∀ i, i ∈ hs)
    (ss : List J) (length : ss.length = hs.length) (i : I) : J :=
  ss[hs.idxOf i]'(by rw [length]; exact List.idxOf_lt_length_of_mem (cover i))

theorem assign_mem [DecidableEq I] (hs : List I) (cover : ∀ i, i ∈ hs)
    (ss : List J) (length : ss.length = hs.length) (i : I) :
    assign hs cover ss length i ∈ ss := List.getElem_mem _

theorem assign_inj [DecidableEq I] (hs : List I) (cover : ∀ i, i ∈ hs)
    (ss : List J) (length : ss.length = hs.length) (distinct : ss.Nodup)
    (i j : I) (eq : assign hs cover ss length i = assign hs cover ss length j) :
    i = j := by
  have h := (distinct.getElem_inj).mp eq
  have hi := List.idxOf_lt_length_of_mem (cover i)
  have hj := List.idxOf_lt_length_of_mem (cover j)
  exact (List.getElem_idxOf hi).symm.trans
    ((show hs[hs.idxOf i] = hs[hs.idxOf j] by simp [h]).trans (List.getElem_idxOf hj))

theorem layout_masks [DecidableEq D] (alpha : Schedule D) (p : alpha.size = 2^32)
    (pos : 0 < t) (size : d = 512*t) :
    ∃ C : Word t D → Mask d, (∀ j, 2 * card (C j) = d) ∧
      ∀ j h, h ≠ j → d ≤ 8 * card (diff (C j) (C h)) := by
  obtain ⟨ss,len,distinct,sep⟩ := masks (32*t) (by omega) (t := d) (by omega)
  have same : ss.length = (indices alpha t).length := by
    rw [indices_size,p,len,Nat.pow_mul]
  let C := assign (indices alpha t) (indices_cover alpha) ss same
  have mem : ∀ i, C i ∈ ss := assign_mem _ _ _ _
  refine ⟨C,fun i => sep.2.1 _ (mem i), ?_⟩
  intro j h ne
  apply sep.2.2 _ (mem j) _ (mem h)
  intro e
  exact ne (assign_inj _ _ _ _ distinct _ _ e).symm

variable [DecidableEq D] (alpha : Schedule D)

/-- No mask or packing assumption. A single choice of requests, layout
    map and list of products works for all groups and biadditive maps.
    All sizes are finite and the excess fraction is at most 3/2^t. -/
theorem digit_panels (hd : alpha.entries.Nodup) (p : alpha.size = 2^32)
    (pos : 0 < m) (width : t = 16*m) (size : d = 512*t) :
    ∃ (ss : List (Mask t)) (C : Word t D → Mask d),
      ss.length = 2^m ∧ ss.Nodup ∧ Separated ss ∧ (∀ j, 2 * card (C j) = d) ∧
      let x := indices alpha d
      let a := indices alpha t
      (wires alpha x a C).length * 2^t ≤ alpha.size^t * alpha.size^d * (2^t + 3) ∧
      ∀ {U : Type u} {V : Type v} {W : Type w} [IntModule U] [IntModule V] [IntModule W]
        (μ : Biadditive U V W) (X : Word t D → Word d D → U)
        (Y : Word t D → Mask t → Key d D → V) (h : Word t D) (S : Mask t),
        S ∈ ss → ∀ r, fromTable x a C (products alpha x a ss C μ X Y) h S r =
          action μ x (C h) (X h) (Y h S) r := by
  obtain ⟨ss,len,nd,sep⟩ := masks m pos width
  obtain ⟨C,half,far⟩ := layout_masks alpha p (t := t) (by omega) size
  have large : 16^8 ≤ alpha.size := by rw [p]; decide
  refine ⟨ss,C,len,nd,sep,half,?_,?_⟩
  · rw [wires_size]
    have hpos : 0 < alpha.entries.length := by unfold Schedule.size at large; omega
    exact joint_budget (Nat.pow_pos (by decide)) (storage_bound alpha large t)
      (slots_relative _ _ C alpha alpha.entries[0] (by omega) size
        (indices_size ..) (indices_size ..) (fun j _ h _ => far j h))
  · intro U V W _ _ _ μ X Y h S hS r
    exact (blocks alpha ss C μ X Y hd large size sep far).2 h S hS r

end ThinMatmul.Panel
