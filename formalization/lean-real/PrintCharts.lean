import PrintMachine
import PrintBoard

/-! A local certificate for a concrete chart, retaining the actual
register injections and the issued program. -/
set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open ReaderPolicy (WindowData)
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open SingleRun.Spare (reserved)
open ColumnX (padded)
open Panel (total)
open SmoothOrders (commonBits)
open Population (ell)
open MultiTensor (delta)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {hm : 0 < m} {A T S X Y : Type}
    {s : Schedule S} {u : Limit} {g : T → ℚ}
variable {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm} {a : ℕ}


def Acts (n D C B : ℕ) (s : Schedule S) (u : Limit) (xs : List X) (ys : List Y)
    (F : History l → Y → X → K hm) (p : A → History l)
    (src : Cells (reserved n D) (More p) ys ↪ S)
    (dst : Cells (reserved n D) A xs ↪ S) (code : Ribbon hm S P) :=
  code.Rated n D C B s true u ∧
    ∀ (data : S → K hm) i j (w : Selected 0 (p j)) (v : Y → K hm),
      (∀ (r : Selected 0 (p j)) y, data (src (i,⟨j,r⟩,y)) =
        one w r (v y.val)) →
      ∀ x : On xs, Layer.run (raw code.fs) data (dst (i,j,x)) =
        total ys (fun y => v y * F w.val y x.val)

variable [DecidableEq S] [DecidableEq A] [DecidableEq X]
    {d : Board n D r A xs → ℚ}

def issueBoard (hm : 0 < m) (hr : r ≤ reserve n D) (hn : 2 ≤ n)
    (sa : Schedule A) (p : A → History l) (e : Entries p xs ys)
    (words : List (WindowData (E m) n r d))
    (rows : Schedule (Carrier (radius n+1) r (Board n D r A xs)))
    (pos : 0 < τ) (wide : Machine.width n ≤ P)
    (emb : Cells (padded n D) A xs ↪ S) (dst : Cells (reserved n D) A xs ↪ S) :=
  printTape (cellRows _ (more p sa) ys) (cellRows _ sa xs) rows
    ((fit hr).trans emb) dst (entry hr p e) (out hr)
    (stamp hm _ hn words pos) wide

theorem checkBoard (hm : 0 < m) {F : History l → Y → X → K hm}
    (hs : s.entries.Nodup) (hy : ys.Nodup) (sa : Schedule A)
    (wide : Machine.width n ≤ P)
    (emb : Cells (padded n D) A xs ↪ S) (dst : Cells (reserved n D) A xs ↪ S)
    (words : List (WindowData (E m) n r d))
    {g₀ : Board n D r A xs → ℝ} (cg : g₀ = (fun x => (d x : ℝ)))
    (hr : r ≤ reserve n D) (hn : 2 ≤ n) (p : A → History l)
    (e : Entries p xs ys) (ws : WindowData.Windows (E m) n r g₀)
    (rows : Schedule (Carrier (radius n+1) r (Board n D r A xs)))
    (nd : rows.entries.Nodup) (pos : 0 < τ) (ind : WindowData.independent ws)
    (live : ∀ (a : Suffix n D r × A) w y, WindowData.allowed ws (a,e a.2 ⟨w,y⟩))
    (preserve : Preserves ws (color hr))
    (test : ∀ (a : Suffix n D r × A) (i : SpareCopies.addresses (radius n) r)
      (w : Selected 0 (p a.2)) (y : On ys) (x : On xs),
      value hm ws (i,a,e a.2 ⟨w,y⟩) (i,a,x) = F w.val y.val x.val)
    (law : ∀ b ∈ (tape (radius n) hn ws).bands τ pos, GradeLaw n D C b rows.entries)
    (bits : ∀ f ∈ (tape (radius n) hn ws).steps, EdgeBits m B f)
    (steps : (6*r+2)*ws.length + moves ws + 2 ≤ u.steps)
    (cap : τ + 16*ws.length + 2 ≤ u.grade)
    (eq : HEq ws (words.map realWindow)) :
    Acts n D C B s u xs ys F p (inBoard hr p e emb) dst
      (issueBoard hm hr hn sa p e words rows pos wide emb dst) := by
  subst g₀
  obtain rfl := eq_of_heq eq
  have active : ∀ z, WindowData.allowed (words.map realWindow) (entry hr p e z).2 := by
    rintro ⟨i,⟨j,w⟩,y⟩
    exact live ((digits hr i).1,j) w y
  obtain ⟨ok,exec⟩ := runTape (u:=u) (cellRows _ (more p sa) ys) (cellRows _ sa xs)
    hm hn _ ind (entry hr p e) active (out hr) ((fit hr).trans emb) dst rows nd hs pos
    law bits wide steps cap _ (stamp_ok hm _ hn words pos law)
  refine ⟨ok,evaluate hs hy _ _ _ (fun a b =>
    value hm (words.map realWindow) (entry hr p e a) (out hr b)) ?_ ?_ exec⟩
  · intro i j w y x
    exact test ((digits hr i).1,j) (digits hr i).2 w y x
  · intro a b ne
    apply off_block ind preserve _ _ (active a)
    rw [inputTag,outputTag]
    exact fun e => ne (Option.some.inj e)

end ThinMatmul.ChainRows.Prefix.Machine.Space
