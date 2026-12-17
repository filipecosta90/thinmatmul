import PrintCharts
import PrintJoined

/-! A nonempty passive schedule supplies the reference row used for
the common window clock. -/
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


@[macro_inline] def Recipe.active [DecidableEq X] [DecidableEq S] [DecidableEq A]
    (z : Recipe n D xs ys F) (hn : 513 ≤ n) (hd : D ≤ n^5)
    (order : m ≤ 2^commonBits n) (ha : 38 ≤ a) (hs : s.entries.Nodup) (hy : ys.Nodup)
    (wide : Machine.width n ≤ P)
    (sa : Schedule A) (na : sa.entries.Nodup) (p : A → History l) (j : A)
    (emb : Cells (padded n D) A xs ↪ S) (dst : Cells (reserved n D) A xs ↪ S) :
    Σ src : Cells (reserved n D) (More p) ys ↪ S, {code : Ribbon hm S P //
      Acts n D 7 (n^29) s (blockLimit n a []) xs ys F p src dst code} := by
  let R := Suffix n D z.r × A
  let c : R := (⟨0,Nat.pow_pos (Nat.two_pow_pos _)⟩,j)
  let k := suffix_schedule n D z.r sa
  have nk := suffix_nd n D z.r sa na
  let key := fun i : R => p i.2
  let wr := z.ws.map fun W => W ∘ key
  have sr : ∀ W ∈ wr, ∀ i, (W i).reset.moves = (W c).reset.moves := by
    intro W hW i
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact z.common U hU _ _
  let words := joined c k nk wr sr
  let layout := (fit z.enough).trans emb
  have pos : 0 < 4*ell n := Nat.mul_pos (by decide) (Population.ell_pos n)
  refine ⟨inBoard z.enough p (fun i => z.e (p i)) emb,
    issueBoard hm z.enough (by omega) sa p (fun i => z.e (p i)) words
      (findRows (imageRows k z.rows) s layout) pos wide emb dst,?_⟩
  rw [findRows_eq]
  let ws := wr.map realFamily
  have same : ∀ W ∈ ws, ∀ i, (W i).reset.moves = (W c).reset.moves := by
    intro W hW i
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact sr U hU _
  let combined := Passive.join c k nk ws same
  have at_key (i : R) : ws.map (· i) = z.ws.map (fun v => realWindow (v (key i))) := by
    simp only [ws,wr,List.map_map,Function.comp_def,realFamily]
  have length : combined.length ≤ 2*ell n := by
    simp only [combined,Passive.length,ws,wr,List.length_map]
    exact z.few
  have short : ∀ W ∈ combined, W.reset.moves ≤ n^7 := by
    apply Passive.local_moves c k nk ws same (· ≤ n^7)
    rw [at_key]
    intro W hW
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact z.depth U hU _
  have small : ∀ W ∈ combined, ∀ x, Edge.Selected (n^6) (W.setup x).control := by
    intro W hW
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hW
    rintro ⟨i,x⟩
    have e : ∀ W ∈ ws, ∀ j x, Edge.Selected (n^6) ((W j).setup x).control := by
      intro W hW j x
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
      obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hU
      exact z.small V hV _ x
    exact e w.val w.property i x
  have b := length_limit hn hd z.short combined short length ha
  have few := (root_limit hn hd z.short).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 6 ≤ 7))
  have law := Passive.grades c k nk ws same (by omega : 2 ≤ n) (radius n) few z.short
    (pull s layout) (pull_nd hs layout) pos z.rows z.nd z.law
  refine checkBoard hm hs hy sa wide emb dst words rfl z.enough (by omega) p (fun i => z.e (p i)) combined _ (pull_nd hs layout) pos
    (Passive.independent c k nk ws same ?_) ?_ ?_ ?_ law (bit_limit hm hn order combined small short)
    b.1 b.2 (heq_of_eq (joined_eq c k nk wr sr same).symm)
  · intro i
    rw [at_key]
    exact z.independent _
  · intro i w y
    apply (Passive.allowed c k nk ws same i _).mpr
    rw [at_key]
    exact z.live (key i) w y
  · exact Passive.preserves c k nk ws same (fun j i =>
      (locate (digits z.enough) (i.1,j)).map (fun t => (t,i.2)))
  · intro i j w y x
    unfold combined
    rw [Passive.value_eq c k nk ws same hm,at_key]
    refine Eq.trans ?_ (z.test (key i) w y x)
    unfold value Carrier.copies
    apply congrArg (fun v => (extension hm).h.map (WindowData.totalMap (z.ws.map (fun v => realWindow (v (key i)))) v x))
    funext t
    simp only [delta,Prod.mk.injEq,true_and,key]
    split <;> simp_all only


end ThinMatmul.ChainRows.Prefix.Machine.Space
