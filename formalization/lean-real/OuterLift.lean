import OuterOrder
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option cleanup.letToHave false
namespace ThinMatmul.ChainRows.Prefix.Outer
open IntegralAlgebra
open IntegralAlgebra.VectorBranch (On Fixed Selected)
open IntegralAlgebra.Initial.Replay.GradeMeter (Bill)
open PackedHistory (History Batch)
open PackedBranch (Job batches)
open HistoryCost
open LiveCap.Computed.Unrank (tariff)
open SingleRun (ranks)
open Cascade.Compile (Poly)
variable {A X Y Z U S : Type} {N B H I d m r n t R K w v : ℕ}
  {xs : List X} {ys : List Y} {l : List Batch} {bs : List (List Job)}

theorem matching (x : History l) (w : Selected 0 x) : Fixed 0 w.val = Fixed 0 x := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h : (b.held = 0 → w.val.1 = x.1) ∧ Fixed 0 x.2 w.val.2 := w.property
    have eq : Fixed 0 w.val.2 = Fixed 0 x.2 := ih x.2 ⟨w.val.2,h.2⟩
    funext j
    change ((b.held = 0 → j.1 = w.val.1) ∧ Fixed 0 w.val.2 j.2) =
      ((b.held = 0 → j.1 = x.1) ∧ Fixed 0 x.2 j.2)
    by_cases i : b.held = 0
    · rw [h.1 i,eq]
    · simp [i,eq]

def restore {p q : A → Prop} (e : p = q) (x : Subtype p) : Subtype q :=
  ⟨x.val, e ▸ x.property⟩

private theorem exchange (p q : A → Prop) [DecidablePred p] [DecidablePred q]
    (e : p = q) (l : List A) :
    (Recover.selectedList p l).map (restore e) = Recover.selectedList q l := by
  subst q
  rename_i i j
  cases Subsingleton.elim i j
  exact List.map_id _

def localOrder (x : History l) (w : Selected 0 x) : Schedule (Selected 0 x) :=
  let h := (table w.val).value.map (restore (matching x w))
  have eq : h = (choices x).entries := by
    dsimp only [h]
    rw [table_eq]
    exact @exchange _ _ _ (Recover.fixedDec 0 w.val) (Recover.fixedDec 0 x)
      (matching x w) (PackedHistory.all l)
  ⟨h,fun i => eq.symm ▸ (choices x).covers i⟩

theorem localOrder_eq (x : History l) (w : Selected 0 x) : localOrder x w = choices x := by
  have h : (localOrder x w).entries = (choices x).entries := by
    simp only [localOrder,table_eq]
    exact @exchange _ _ _ (Recover.fixedDec 0 w.val) (Recover.fixedDec 0 x)
      (matching x w) (PackedHistory.all l)
  cases e : localOrder x w
  cases f : choices x
  rw [e,f] at h
  cases h
  rfl

def count (H R B : ℕ) := 44*H*R*(2*H+1)^2 + 10*(R+B+1) + (6*B+5)

def pick [DecidableEq X] [DecidableEq Y] (ok : Room l xs ys)
    (nx : xs.Nodup) (ny : ys.Nodup) (x : History l) (w : Selected 0 x)
    (y : On ys) : Bill (On xs) :=
  let t := localOrder x w
  have h : t.entries.Nodup := by rw [show t = choices x from localOrder_eq x w];exact choices_nd x
  let e := ordered (sigmaSchedule t (fun _ => keys ys)) (keys xs)
    (sigma_nd t _ h (fun _ => ny.attach)) nx.attach (ok x)
  let v := e.read ⟨w,y⟩
  ⟨v.out,tariff (table w.val) + 10*(ranks l + xs.length+1) + v.fee⟩

theorem pick_eq [DecidableEq X] [DecidableEq Y] (ok : Room l xs ys)
    (nx : xs.Nodup) (ny : ys.Nodup) (x : History l) (w : Selected 0 x)
    (y : On ys) :
    (pick ok nx ny x w y).out =
      serial (sigmaSchedule (choices x) (fun _ => keys ys)) (keys xs) (ok x) ⟨w,y⟩ ∧
    (pick ok nx ny x w y).fee ≤ count (height l) (ranks l) xs.length := by
  unfold pick
  dsimp only
  have h : (localOrder x w).entries.Nodup := by rw [localOrder_eq]; exact choices_nd x
  let e := ordered (sigmaSchedule (localOrder x w) (fun _ => keys ys)) (keys xs)
    (sigma_nd _ _ h (fun _ => ny.attach)) nx.attach (ok x)
  refine ⟨(e.ok ⟨w,y⟩).trans ?_, Nat.add_le_add (Nat.add_le_add_right (table_price w.val) _) ?_⟩
  · rw [localOrder_eq]
  · have b := e.bound ⟨w,y⟩
    change _ ≤ 6*xs.attach.length+5 at b
    rw [List.length_attach] at b
    exact b
end ThinMatmul.ChainRows.Prefix.Outer
