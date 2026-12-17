import ChainResetParallel
import ChainStageBlocks

/-! The active windows consume just r spare digits. All remaining
digits are passive coordinates, and their radix stays unchanged. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Space
open IntegralAlgebra IntegralLayers WindowPower BudgetTransfer
open Initial (radius reserve)
open ColumnX (padded)
open SingleRun.Spare (reserved)
open PackedHistory (History Batch)
open VectorBranch (On Selected)
open ReaderPolicy (WindowData)
open MultiTensor (delta)
open scoped Classical
noncomputable section
variable {m n D C B P r τ : ℕ} {hm : 0 < m} {S A X Y : Type}
  {s : Schedule S} {xs : List X} {ys : List Y} {l : List Batch} {u : Limit}

abbrev Suffix (n D r : ℕ) := Fin (radius n^(reserve n D-r))
abbrev Board (n D r : ℕ) (A : Type) (xs : List X) := (Suffix n D r × A) × On xs
abbrev Entries (p : A → History l) (xs : List X) (ys : List Y) :=
  ∀ j, (Σ _ : Selected 0 (p j), On ys) ↪ On xs

def entries (ok : Room l xs ys) (p : A → History l) : Entries p xs ys :=
  fun j => (ok (p j)).some

/-- Unused digits do not acquire a spare symbol. -/
theorem capacity (hr : r ≤ reserve n D) :
    radius n^(reserve n D-r)*(radius n+1)^r ≤ padded n D := by
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ (radius n))
    (reserve n D-r))).trans
  rw [← pow_add,Nat.sub_add_cancel hr]
  exact le_rfl

def address (h : ℕ) : ∀ k, SpareCopies.addresses h k ≃ Fin (h^k)
  | 0 => by
    rw [SpareCopies.addresses,pow_zero]
    exact ⟨fun _ => 0,fun _ => (),fun _ => rfl,fun _ => Subsingleton.elim ..⟩
  | k+1 => by
    rw [SpareCopies.addresses,pow_succ']
    exact ((Equiv.refl _).prodCongr (address h k)).trans finProdFinEquiv

def fit (hr : r ≤ reserve n D) :
    Carrier (radius n+1) r (Board n D r A xs) ↪ Cells (padded n D) A xs where
  toFun z := (Fin.castLE (capacity hr) (finProdFinEquiv
    (z.2.1.1,address (radius n+1) r z.1)),z.2.1.2,z.2.2)
  inj' := by
    rintro ⟨i,⟨a,j⟩,x⟩ ⟨i',⟨a',j'⟩,x'⟩ e
    obtain ⟨eq,t⟩ := Prod.mk.inj e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj t
    obtain ⟨rfl,eq⟩ := Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective _ eq))
    obtain rfl := (address (radius n+1) r).injective eq
    rfl

def digits (hr : r ≤ reserve n D) :
    Fin (reserved n D) ↪ Suffix n D r × SpareCopies.addresses (radius n) r :=
  ⟨PackedFourier.X.stripe (Nat.two_pow_pos _) hr,PackedFourier.X.stripe_inj (Nat.two_pow_pos _) hr⟩

def out (hr : r ≤ reserve n D) :
    Cells (reserved n D) A xs ↪ Carrier (radius n) r (Board n D r A xs) where
  toFun z := ((digits hr z.1).2,⟨(digits hr z.1).1,z.2.1⟩,z.2.2)
  inj' := by
    rintro ⟨i,j,x⟩ ⟨i',j',x'⟩ e
    obtain ⟨q,t⟩ := Prod.mk.inj e
    obtain ⟨a,rfl⟩ := Prod.mk.inj t
    obtain ⟨b,rfl⟩ := Prod.mk.inj a
    obtain rfl := (digits hr).injective (Prod.ext b q)
    rfl

def entry (hr : r ≤ reserve n D) (p : A → History l) (e : Entries p xs ys) :
    Cells (reserved n D) (More p) ys ↪ Carrier (radius n) r (Board n D r A xs) where
  toFun z := out hr (z.1,z.2.1.1,e z.2.1.1 ⟨z.2.1.2,z.2.2⟩)
  inj' := by
    rintro ⟨i,⟨j,w⟩,x⟩ ⟨i',⟨j',w'⟩,x'⟩ h
    obtain ⟨rfl,t⟩ := Prod.mk.inj ((out hr).injective h)
    obtain ⟨rfl,q⟩ := Prod.mk.inj t
    have eq := (e j).injective q
    obtain rfl : w = w' := congrArg Sigma.fst eq
    obtain rfl : x = x' := congrArg (fun z => z.2) eq
    rfl

def color (hr : r ≤ reserve n D) (z : Carrier (radius n) r (Board n D r A xs)) :
    Option (Fin (reserved n D) × A) :=
  (locate (digits hr) (z.2.1.1,z.1)).map fun i => (i,z.2.1.2)

theorem outputTag (hr : r ≤ reserve n D) (z : Cells (reserved n D) A xs) :
    color hr (out hr z) = some (z.1,z.2.1) := by
  change (locate (digits hr) (digits hr z.1)).map _ = _
  rw [locate_at]
  rfl

theorem inputTag (hr : r ≤ reserve n D) (p : A → History l) (e : Entries p xs ys)
    (z : Cells (reserved n D) (More p) ys) :
    color hr (entry hr p e z) = some (z.1,z.2.1.1) :=
  outputTag hr (z.1,z.2.1.1,e z.2.1.1 ⟨z.2.1.2,z.2.2⟩)

theorem still (hr : r ≤ reserve n D) {g : Board n D r A xs → ℝ}
    (ws : WindowData.Windows (E m) n r g)
    (stay : ∀ W ∈ ws, ∀ x a b, (W.part.put x a).1 = (W.part.put x b).1) :
    Preserves ws (color hr) := by
  intro W hW i x a b
  change (locate (digits hr) ((W.part.put x a).1.1,i)).map (fun k => (k,(W.part.put x a).1.2)) =
    (locate (digits hr) ((W.part.put x b).1.1,i)).map (fun k => (k,(W.part.put x b).1.2))
  rw [stay W hW x a b]
variable {g : Board n D r A xs → ℝ} {F : History l → Y → X → K hm}

theorem charts (hr : r ≤ reserve n D) (hn : 2 ≤ n) (p : A → History l)
    (e : Entries p xs ys) (ws : WindowData.Windows (E m) n r g)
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
    (cap : τ + 16*ws.length + 2 ≤ u.grade) :
    Charts n D C B hn u xs ys F p := by
  refine ⟨Board n D r A xs,g,r,radius n,τ,pos,ws,rows,fit hr,
    entry hr p e,out hr,color hr,ind,nd,?_,preserve,inputTag hr p e,outputTag hr,
    ?_,law,bits,steps,cap⟩
  · rintro ⟨i,⟨j,w⟩,y⟩
    exact live ((digits hr i).1,j) w y
  · intro i j w y x
    exact test ((digits hr i).1,j) (digits hr i).2 w y x

/-- Restrict the register schedule to the image of an injection. -/
def pull (s : Schedule S) (e : A ↪ S) : Schedule A where
  entries := s.entries.filterMap (locate e)
  covers i := List.mem_filterMap.mpr ⟨e i,s.covers _,locate_at e i⟩

theorem pull_nd (hs : s.entries.Nodup) (e : A ↪ S) : (pull s e).entries.Nodup :=
  List.Nodup.filterMap (fun i j k hi hj =>
    (locate_some e i k hi).symm.trans (locate_some e j k hj)) hs

def suffix_schedule (n D r : ℕ) (sa : Schedule A) : Schedule (Suffix n D r × A) :=
  IntegralAlgebra.Parallel.copies _ sa

theorem suffix_nd (n D r : ℕ) (sa : Schedule A) (na : sa.entries.Nodup) :
    (suffix_schedule n D r sa).entries.Nodup :=
  IntegralAlgebra.Parallel.distinct _ _ na

def passive (x : On xs) (room : Cells (padded n D) A xs ↪ S) : A ↪ S :=
  ⟨fun j => room (⟨0,Nat.pow_pos (Nat.succ_pos _)⟩,j,x),
    fun _ _ h => congrArg (fun t => t.2.1) (room.injective h)⟩

private def empty (hm : 0 < m) (n D C P B : ℕ) (s : Schedule S) (u : Limit) :
    Program hm n D C P B s true u :=
  ⟨[],Nat.zero_le _,Nat.zero_le _,by simp [cleared],
    fun _ => ⟨Graded.empty ..,rfl,Nat.zero_le _⟩⟩

/-- The case of empty boards is free. On a nonempty board the available
space supplies a finite schedule of the passive indices. -/
theorem parallel (hn : 2 ≤ n) (hs : s.entries.Nodup) (hy : ys.Nodup) (wide : width n ≤ P)
    (room : Room l xs ys)
    (build : ∀ (A : Type) (p : A → History l) (_a : A) (_x : On xs) (sa : Schedule A),
      sa.entries.Nodup → Nonempty (Cells (padded n D) A xs ↪ S) →
      Charts n D C B hn u xs ys F p) :
    Parallel n D C P B s u xs ys F := by
  intro A p fit dst
  by_cases filled : Nonempty (A × On xs)
  · obtain ⟨a,x⟩ := filled
    obtain ⟨T,g,r,h,τ,pos,ws,rows,embed,src₀,dst₀,color,ind,nd,live,keep,ti,to',test,
      law,bits,steps,cap⟩ := build A p a x _ (pull_nd hs (passive x fit)) ⟨fit⟩
    obtain ⟨src,code,exec⟩ := compile hm hn ws ind src₀ live dst₀ (embed.trans fit)
      dst rows nd hs pos law bits wide steps cap
    refine ⟨src,code,evaluate hs hy src dst code.fs
      (fun a b => value hm ws (src₀ a) (dst₀ b)) test ?_ exec⟩
    intro a b ne
    apply off_block ind keep _ _ (live a)
    rw [to',ti]
    exact fun e => ne (Option.some.inj e)
  refine ⟨room.lift p dst,empty ..,?_⟩
  intro _ _ j _ _ _ x
  exact False.elim (filled ⟨j,x⟩)

end
end ThinMatmul.ChainRows.Prefix.Machine.Space
