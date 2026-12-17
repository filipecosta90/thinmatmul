import ChainRowTrim

/-! The retained parent rows need only embed in the allocated rows.
This permits cropping to a multiple of the full digit product, including
the shared indices, before a block begins. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra
open PackedBranch (Group Plan Shapes Job Dots Pooled Pools config returned)
open IntegralAlgebra.VectorBranch (On)
open SmoothOrders (commonBits)
open PackedHistory (History Batch)
noncomputable section
variable {m n D P t H I : ℕ} {hm : 0 < m} {S X Y : Type} {s : Schedule S}
  {xs : List X} {ys : List Y} {l : List Batch} {F : History l → Y → X → K hm}
  {jobs : List Job} {U V : Shapes t} {x : Pools} {d : Dots}

def Retained (n D : ℕ) (xs : List X) (ys : List Y) (F : History l → Y → X → K hm) : Prop :=
  ∃ (T : Type) (ts : List T) (e : On ts ↪ On xs) (G : History l → Y → T → K hm),
    Model n D ts ys G ∧
    (∀ w (y : On ys) (z : On ts), G w y.val z.val = F w y.val (e z).val) ∧
    (∀ w (y : On ys) (x : On xs), (∀ z, e z ≠ x) → F w y.val x.val = 0)

theorem Model.retain (z : Model n D xs ys F) : Retained n D xs ys F :=
  ⟨X,xs,Function.Embedding.refl _,F,z,fun _ _ _ => rfl,
    fun _ _ x h => False.elim (h x rfl)⟩

theorem Model.room (z : Model n D xs ys F) : Room l xs ys := by
  obtain ⟨_,_,_,e,_⟩ := z
  exact fun j => ⟨e j⟩

private theorem fit_pad (hn : 513 ≤ n) (j : List Job) :
    let u := wiring + blockLimit n 38 []
    let v := blockLimit n 39 j
    u.steps ≤ v.steps ∧ u.grade ≤ v.grade ∧ u.power ≤ v.power := by
  have p : 0 < n^38 := Nat.pow_pos (by omega)
  have h := Nat.mul_le_mul_left (n^38) (show 2 ≤ n by omega)
  have := Population.ell_pos n
  change 1 + n^38 ≤ n^39 ∧ 1 + 38*Population.ell n ≤ 39*Population.ell n ∧ 0+0 ≤ 0
  rw [show n^39 = n^38*n from pow_succ n 38]
  omega

theorem Retained.parallel (z : Retained n D xs ys F) (hn : 513 ≤ n) (hd : D ≤ n^5)
    (order : m ≤ 2^commonBits n) (hs : s.entries.Nodup) (hy : ys.Nodup)
    (wide : width n ≤ P) (j : List Job) :
    Parallel n D 7 P (n^29) s (blockLimit n 39 j) xs ys F := by
  obtain ⟨T,ts,e,G,model,good,zero⟩ := z
  have h := Parallel.pad e good zero (model.parallel hn hd order le_rfl hs hy wide model.room)
  intro A p layout dst
  obtain ⟨src,code,run⟩ := h A p layout dst
  obtain ⟨depth,cost,power⟩ := fit_pad hn j
  refine ⟨src,⟨code.fs,code.depth.trans depth,code.power.trans power,code.bits,?_⟩,run⟩
  intro yes
  obtain ⟨q,hq,le⟩ := code.grade yes
  exact ⟨q,hq,le.trans cost⟩

def ActiveBlock (n D : ℕ) (reader : Group.Reader (K hm)) (I : ℕ) (pos : 0 < H)
    (q : Plan t jobs U V) (ok : Pooled jobs H d x) : Prop :=
  Retained n D ((config I d U).tensor (K hm)).xs
    ((config I (returned jobs H d) V).tensor (K hm)).xs
    (fun w => ((reader.block q I pos ok).run w).maps.left)

theorem ActiveBlock.block {reader : Group.Reader (K hm)} {pos : 0 < H} {q : Plan t jobs U V}
    {ok : Pooled jobs H d x} (hn : 513 ≤ n) (hd : D ≤ n^5) (order : m ≤ 2^commonBits n)
    (hs : s.entries.Nodup) (wide : width n ≤ P) (w : ActiveBlock n D reader I pos q ok) :
    Block n D 7 P (n^29) s (blockLimit n 39) reader I pos q ok :=
  Retained.parallel w hn hd order hs (MultiState.Config.distinct _).1 wide jobs

end
end ThinMatmul.ChainRows.Prefix.Machine.Space
