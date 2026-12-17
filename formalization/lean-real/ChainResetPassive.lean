import ChainResetParallel
import ChainResetGrades

/-! Passive coordinates can choose different charts, histories, and
matrix coefficients, provided each corresponding window has the
same number of corrections. A passive coordinate becomes part of
the residue-class index and takes no active digit. -/
namespace ThinMatmul.ChainRows.Prefix.Machine.Passive
open IntegralAlgebra WindowPower
open ReaderPolicy (WindowData)
open BlockVariance.Reader (Space)
open scoped Classical
noncomputable section
attribute [local instance] Lean.Grind.Semiring.natCast
variable {m n D C P B Q r h τ : ℕ} {A T L : Type} {g : T → ℝ}
    (c : A) (s : Schedule A) (nd : s.entries.Nodup)

section One
variable (w : A → WindowData (E m) n r g)

def classes : Schedule (Σ i, (w i).X) where
  entries := s.entries.flatMap fun i => (w i).classes.entries.map (Sigma.mk i)
  covers z := List.mem_flatMap.mpr ⟨z.1,s.covers _,List.mem_map.mpr
    ⟨z.2,(w z.1).classes.covers _,rfl⟩⟩

include nd in
theorem distinct : (classes s w).entries.Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    exact (w i).distinct.map (fun x y e => by cases e; rfl)
  · refine List.Pairwise.imp ?_ nd
    intro i j ne x hx y hy e
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Sigma.fst e)

def part : Partition (A × T) (fun x : Σ i, (w i).X => Space ((w x.1).readers x.2)) where
  put x z := (x.1,(w x.1).part.put x.2 z)
  get y := ⟨⟨y.1,((w y.1).part.get y.2).1⟩,((w y.1).part.get y.2).2⟩
  left := by
    rintro ⟨i,x⟩ z
    exact congrArg (fun u : Σ x, Space ((w i).readers x) =>
      (⟨⟨i,u.1⟩,u.2⟩ : Σ y : (Σ j, (w j).X), Space ((w y.1).readers y.2)))
      ((w i).part.left x z)
  right y := Prod.ext rfl ((w y.1).part.right y.2)

def lift (same : ∀ i, (w i).reset.moves = (w c).reset.moves) :
    WindowData (E m) n r (g ∘ Prod.snd : A × T → ℝ) where
  X := Σ i, (w i).X
  ref := ⟨c,(w c).ref⟩
  classes := classes s w
  distinct := distinct s nd w
  readers x := (w x.1).readers x.2
  count x := (w x.1).count x.2
  part := part w
  setup x := (w x.1).setup x.2
  common := by
    rintro ⟨i,x⟩
    exact ((w i).common x).trans
      (((w i).actions.symm.trans (same i)).trans (w c).actions)
  offset x := (w x.1).offset x.2
  fixed x := (w x.1).fixed x.2

theorem valid (same : ∀ i, (w i).reset.moves = (w c).reset.moves) (i : A) (x : T) :
    (lift c s nd w same).valid (i,x) ↔ (w i).valid x := by
  constructor
  · intro hw j z hz
    exact hw ⟨i,j⟩ z (Prod.ext rfl hz)
  · rintro hw ⟨j,y⟩ z e
    change (j,(w j).part.put y z) = (i,x) at e
    obtain ⟨rfl,hx⟩ := Prod.mk.inj e
    exact hw y z hx

theorem summed (same : ∀ i, (w i).reset.moves = (w c).reset.moves) (i : A)
    (v : A × T → E m) (x : T) :
    (lift c s nd w same).summed v (i,x) = (w i).summed (fun t => v (i,t)) x := rfl

end One

variable (ws : List (A → WindowData (E m) n r g))
    (common : ∀ w ∈ ws, ∀ i, (w i).reset.moves = (w c).reset.moves)

def join : WindowData.Windows (E m) n r (g ∘ Prod.snd : A × T → ℝ) :=
  ws.attach.map fun w => lift c s nd w.val (common _ w.property)

theorem length : (join c s nd ws common).length = ws.length := by simp [join]

theorem moves_eq : moves (join c s nd ws common) = moves (ws.map (· c)) := by
  simp only [moves,join,List.map_map,Function.comp_def]
  change (ws.attach.map (fun w => (w.val c).reset.moves)).sum = _
  change (ws.attach.map ((fun w => (w c).reset.moves) ∘ Subtype.val)).sum = _
  rw [← List.map_map,List.attach_map_subtype_val]

theorem allowed (i : A) (x : T) : WindowData.allowed (join c s nd ws common) (i,x) ↔
    WindowData.allowed (ws.map (· i)) x := by
  constructor
  · intro hw u hu
    obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hu
    exact (valid c s nd w (common _ hw') i x).mp
      (hw _ (List.mem_map.mpr ⟨⟨w,hw'⟩,List.mem_attach ..,rfl⟩))
  · intro hw u hu
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
    exact (valid c s nd w.val (common _ w.property) i x).mpr
      (hw _ (List.mem_map.mpr ⟨w.val,w.property,rfl⟩))

theorem preserves (f : SpareCopies.addresses h r → A → L) :
    Preserves (join c s nd ws common) (fun z => f z.1 z.2.1) := by
  intro W hW
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hW
  exact fun _ _ _ _ => rfl

theorem cons {w : A → WindowData (E m) n r g} (ok : ∀ z ∈ w::ws, ∀ i,
    (z i).reset.moves = (z c).reset.moves) :
    join c s nd (w::ws) ok = lift c s nd w (ok _ List.mem_cons_self) ::
      join c s nd ws (fun _ hz => ok _ (List.mem_cons_of_mem w hz)) := by
  simp [join,List.attach_cons]

theorem independent (ind : ∀ i, WindowData.independent (ws.map (· i))) :
    WindowData.independent (join c s nd ws common) := by
  induction ws with
  | nil => trivial
  | cons w ws ih =>
    rw [cons]
    let ok := fun z hz => common z (List.mem_cons_of_mem w hz)
    refine ⟨?_,ih ok (fun i => (ind i).2)⟩
    rintro ⟨i,y⟩ x x' live
    exact (allowed c s nd ws ok i _).mpr
      ((ind i).1 y x x' ((allowed c s nd ws ok i _).mp live))

theorem total (i : A) (v : A × T → E m) (x : T) :
    WindowData.totalMap (join c s nd ws common) v (i,x) =
      WindowData.totalMap (ws.map (· i)) (fun y => v (i,y)) x := by
  induction ws generalizing v with
  | nil => rfl
  | cons w ws ih =>
    rw [cons,List.map_cons,WindowData.totalMap,WindowData.totalMap,Function.comp_apply,
      Function.comp_apply,ih]
    rfl

theorem value_eq (hm : 0 < m) (i : A) (j : SpareCopies.addresses h r) (x y : T) :
    value hm (join c s nd ws common) (j,i,x) (j,i,y) =
      value hm (ws.map (· i)) (j,x) (j,y) := by
  simp only [value,Carrier.copies,total,MultiTensor.delta,Prod.mk.injEq,true_and]

end
end ThinMatmul.ChainRows.Prefix.Machine.Passive
