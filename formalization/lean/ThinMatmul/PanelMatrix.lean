import ThinMatmul.PanelIndex

/-!
# Matrix coordinates of a simultaneous panel

A batch performs Q square-by-panel products. Each result is indexed
by an ordinary block number, row, and column. Unused masks serve as
padding and are never read as output.
-/

namespace ThinMatmul.Panel
open ThinMatmul.DisjointRecovery ThinMatmul.Universal Lean.Grind
universe u v w
variable {I D : Type} {U : Type u} {V : Type v} {W : Type w}
  [IntModule U] [IntModule V] [IntModule W] {d s Q n : Nat}

def pick (l : List I) (room : n ≤ l.length) (i : Fin n) := l[i.val]'(by omega)

theorem rank_pick [DecidableEq I] (pos : 0 < n) (l : List I) (room : n ≤ l.length)
    (nd : l.Nodup) (i : Fin n) : rank pos l (pick l room i) = i := by
  have e : l.idxOf (pick l room i) = i.val :=
    nd.getElem_inj.mp (List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.getElem_mem _)))
  apply Fin.ext
  simp [rank, e, i.isLt]

theorem square_action [DecidableEq D] (alpha : Schedule D) (z : D)
    (pos : 0 < s) (nd : alpha.entries.Nodup) (size : s = alpha.size ^ (d/2))
    (C : Mask d) (half : 2*card C = d)
    (μ : Biadditive U V W) (X : Fin s → Fin s → U) (Y : Fin s → V) (r : Fin s) :
    action μ (indices alpha d) C
      (fun i => X (pairIndex alpha z pos C i).1 (pairIndex alpha z pos C i).2)
      (fun k => Y (position alpha z pos (compl C) k))
      (selectRow alpha z pos C r) =
    total (List.finRange s) (fun j => μ.apply (X r j) (Y j)) := by
  let f := fun rc : Fin s × Fin s => if rc.1 = r then μ.apply (X rc.1 rc.2) (Y rc.2) else 0
  refine Eq.trans ?_ ((total_perm f (pair_perm alpha z pos nd size C half)).trans ?_)
  · rw [total_map]
    apply total_congr
    intro i _
    simp only [f, selectRow_eq alpha z pos nd size C half]
    rfl
  · change total ((List.finRange s).flatMap fun i => (List.finRange s).map (i, ·)) f = _
    rw [total_pairs]
    refine Eq.trans ?_ ((total_delta _ (List.nodup_finRange s) r
      (total (List.finRange s) (fun j => μ.apply (X r j) (Y j)))).trans
      (ite_eq_left (List.mem_finRange r)))
    apply total_congr
    intro i _
    by_cases h : i = r
    · simp [f,h]
    · simp [f,h,Ne.symm h,total_zero]

structure Batch (Q s n : Nat) where
  p : Nat
  alpha : Schedule (Fin p)
  z : Fin p
  nd : alpha.entries.Nodup
  t : Nat
  d : Nat
  ss : List (Mask t)
  C : Word t (Fin p) → Mask d
  nds : ss.Nodup
  sep : Separated ss
  half : ∀ h, 2 * card (C h) = d
  room : n ≤ ss.length
  many : Q = alpha.size ^ t
  side : s = alpha.size ^ (d/2)
  pq : 0 < Q
  ps : 0 < s
  pn : 0 < n

namespace Batch
variable (B : Batch Q s n)

def cost := (wires B.alpha (indices B.alpha B.d) (indices B.alpha B.t) B.C).length

theorem enough : Q ≤ (indices B.alpha B.t).length := by rw [indices_size]; exact Nat.le_of_eq B.many

variable (μ : Biadditive U V W) (X : Fin Q → Fin s → Fin s → U)
  (Y : Fin Q → Fin s → Fin n → V)

def left (h : Word B.t (Fin B.p)) (i : Word B.d (Fin B.p)) :=
  let x := pairIndex B.alpha B.z B.ps (B.C h) i
  X (rank B.pq (indices B.alpha B.t) h) x.1 x.2

def right (h : Word B.t (Fin B.p)) (S : Mask B.t) (k : Key B.d (Fin B.p)) :=
  Y (rank B.pq (indices B.alpha B.t) h) (position B.alpha B.z B.ps (compl (B.C h)) k)
    (rank B.pn B.ss S)

def table := products B.alpha (indices B.alpha B.d) (indices B.alpha B.t)
  B.ss B.C μ (B.left X) (B.right Y)

theorem table_length : (B.table μ X Y).length = B.cost := List.length_map _

def run :=
  let T := B.table μ X Y
  fun (j : Fin Q) (r : Fin s) (k : Fin n) =>
    let h := pick (indices B.alpha B.t) B.enough j
    fromTable (indices B.alpha B.d) (indices B.alpha B.t) B.C T
      h (pick B.ss B.room k) (selectRow B.alpha B.z B.ps (B.C h) r)

theorem run_correct (j : Fin Q) (r : Fin s) (k : Fin n) :
    B.run μ X Y j r k =
    total (List.finRange s) (fun l => μ.apply (X j r l) (Y j l k)) := by
  let h := pick (indices B.alpha B.t) B.enough j
  have he := rank_pick B.pq (indices B.alpha B.t) B.enough (indices_nodup B.alpha B.nd B.t) j
  have ke := rank_pick B.pn B.ss B.room B.nds k
  unfold run table
  dsimp only
  rw [fromTable_correct _ _ _ _ _ _ _ _ (indices_nodup B.alpha B.nd B.t)
    B.sep _ (indices_cover ..) (pick B.ss B.room k) (show pick B.ss B.room k ∈ B.ss from List.getElem_mem _)]
  unfold left right
  simp only [he,ke]
  exact square_action B.alpha B.z B.ps B.nd B.side (B.C h) (B.half h)
    μ (X j) (fun l => Y j l k) r

end Batch
end ThinMatmul.Panel
