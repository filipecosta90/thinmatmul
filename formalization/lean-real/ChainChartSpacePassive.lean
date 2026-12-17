import ChainChartSpace
import ChainResetPassiveRows
import ChainEdgeControl
import ChainBounds

/-! A family of tests on single physical blocks. All held histories
share the timing and the grade. Each can use its own entry addresses,
partitions and sequence of reader controls. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra WindowPower
open Initial (radius reserve)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open ReaderPolicy (WindowData)
open SmoothOrders (commonBits)
open Population (ell)
open MultiTensor (delta)
open scoped Classical
noncomputable section
variable {m n D P a : ℕ} {hm : 0 < m} {S X Y : Type} {s : Schedule S}
  {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm}

def Model (n D : ℕ) (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) : Prop :=
  ∃ (r : ℕ) (g : On xs → ℝ) (rows : Schedule (Carrier (radius n+1) r (On xs)))
    (e : ∀ j : History l, (Σ _ : Selected 0 j, On ys) ↪ On xs)
    (ws : List (History l → WindowData (E m) n r g)),
    r ≤ 4*D ∧ r ≤ reserve n D ∧ rows.entries.Nodup ∧
    Tests n D 7 rows.entries (4*ell n) (g ∘ Prod.snd) ∧
    ws.length ≤ 2*ell n ∧
    (∀ W ∈ ws, ∀ i j, (W i).reset.moves = (W j).reset.moves) ∧
    (∀ W ∈ ws, ∀ j, (W j).reset.moves ≤ n^7) ∧
    (∀ W ∈ ws, ∀ j x, Edge.Selected (n^6) ((W j).setup x).control) ∧
    (∀ j, WindowData.independent (ws.map (· j))) ∧
    (∀ j w y, WindowData.allowed (ws.map (· j)) (e j ⟨w,y⟩)) ∧
    ∀ j (w : Selected 0 j) (y : On ys) (x : On xs),
      (extension hm).h.map (WindowData.totalMap (ws.map (· j)) (delta (e j ⟨w,y⟩)) x) =
        F w.val y.val x.val

set_option maxRecDepth 3500 in
set_option maxHeartbeats 1200000 in
theorem Model.parallel (z : Model n D xs ys F) (hn : 513 ≤ n) (hd : D ≤ n^5)
    (order : m ≤ 2^commonBits n) (ha : 38 ≤ a) (hs : s.entries.Nodup) (hy : ys.Nodup)
    (wide : width n ≤ P) (room : Room l xs ys) :
    Parallel n D 7 P (n^29) s (blockLimit n a []) xs ys F := by
  obtain ⟨zr,zg,zrows,ze,zws,zshort,zenough,znd,zouter,zfew,zcommon,zdepth,zsmall,zindependent,zlive,ztest⟩ := z
  apply Space.parallel (by omega) hs hy wide room
  intro A p j _ sa na space
  obtain ⟨emb⟩ := space
  let R := Suffix n D zr × A
  let c : R := (⟨0,Nat.pow_pos (Nat.two_pow_pos _)⟩,j)
  let k := suffix_schedule n D zr sa
  have nk := suffix_nd n D zr sa na
  let key := fun i : R => p i.2
  let ws := zws.map fun W => W ∘ key
  have same : ∀ W ∈ ws, ∀ i, (W i).reset.moves = (W c).reset.moves := by
    intro W hW i
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact zcommon U hU _ _
  let joined := Passive.join c k nk ws same
  have at_key (i : R) : ws.map (· i) = zws.map (· (key i)) := by
    simp only [ws,List.map_map,Function.comp_def]
  let layout := (fit zenough).trans emb
  have length : joined.length ≤ 2*ell n := by
    rw [show joined.length = ws.length from Passive.length c k nk ws same,
      show ws.length = zws.length from List.length_map _]
    exact zfew
  have short : ∀ W ∈ joined, W.reset.moves ≤ n^7 := by
    apply Passive.local_moves c k nk ws same (· ≤ n^7)
    rw [at_key]
    intro W hW
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
    exact zdepth U hU _
  have small : ∀ W ∈ joined, ∀ x, Edge.Selected (n^6) (W.setup x).control := by
    intro W hW
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hW
    rintro ⟨i,x⟩
    have e : ∀ W ∈ ws, ∀ j x, Edge.Selected (n^6) ((W j).setup x).control := by
      intro W hW j x
      obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hW
      exact zsmall U hU _ x
    exact e w.val w.property i x
  have b := length_limit hn hd zshort joined short length ha
  have pos : 0 < 4*ell n := Nat.mul_pos (by decide) (Population.ell_pos n)
  have few := (root_limit hn hd zshort).trans
    (Nat.pow_le_pow_right (by omega : 0 < n) (by decide : 6 ≤ 7))
  have law := Passive.grades c k nk ws same (by omega : 2 ≤ n) (radius n) few zshort
    (pull s layout) (pull_nd hs layout) pos zrows znd zouter
  refine charts zenough (by omega) p (fun i => ze (p i)) joined _ (pull_nd hs layout) pos
    (Passive.independent c k nk ws same ?_) ?_ ?_ ?_ law (bit_limit hm hn order joined small short)
    b.1 b.2
  · intro i
    rw [at_key]
    exact zindependent _
  · intro i w y
    apply (Passive.allowed c k nk ws same i _).mpr
    rw [at_key]
    exact zlive (key i) w y
  · exact Passive.preserves c k nk ws same (fun j i =>
      (locate (digits zenough) (i.1,j)).map (fun t => (t,i.2)))
  · intro i j w y x
    unfold joined
    rw [Passive.value_eq c k nk ws same hm,at_key]
    refine Eq.trans ?_ (ztest (key i) w y x)
    unfold value Carrier.copies
    apply congrArg (fun v => (extension hm).h.map (WindowData.totalMap (zws.map (· (key i))) v x))
    funext t
    simp only [delta,Prod.mk.injEq,true_and,key]

section Block
open PackedBranch (Group Job Plan Pools Pooled Shapes Dots config returned)
variable {t H I : ℕ} {jobs : List Job} {U V : Shapes t} {x : Pools} {d : Dots}

def BlockModel (n D : ℕ) (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H)
    (q : Plan t jobs U V) (ok : Pooled jobs H d x) : Prop :=
  Model n D ((config I d U).tensor (K hm)).xs
    ((config I (returned jobs H d) V).tensor (K hm)).xs
    (fun w => ((reader.block q I pos ok).run w).maps.left)

theorem BlockModel.block {reader : Group.Reader (K hm)} {pos : 0 < H} {q : Plan t jobs U V}
    {ok : Pooled jobs H d x} (hn : 513 ≤ n) (hd : D ≤ n^5) (order : m ≤ 2^commonBits n)
    (ha : 38 ≤ a) (hs : s.entries.Nodup) (wide : width n ≤ P)
    (w : BlockModel n D reader I pos q ok) :
    Block n D 7 P (n^29) s (blockLimit n a) reader I pos q ok := by
  exact Model.parallel w hn hd order ha hs (MultiState.Config.distinct _).1 wide
    (block_room hm q I pos ok)

end Block
end
end ThinMatmul.ChainRows.Prefix.Machine.Space

