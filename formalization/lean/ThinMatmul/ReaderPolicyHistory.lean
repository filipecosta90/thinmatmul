import ThinMatmul.ReaderPolicyLayout

/-!
# Updating the live coordinates from a policy

Use the current shape to choose a rounded split. Only the orientation
and shift have to be specified on an active root, as functions of the
frame. The numeric guard limits the use of a split to cases covered by
the shift divisibility and size estimates. The guard cannot affect which
classes are read on other roots.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
open ThinMatmul.PackedHistory (Batch Policy)
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a b : Reader K N}

structure Setup (l : List (Reader K N)) where
  leg : Fin 3
  held : Held
  batches : List Batch
  policy : Policy Nat batches
  layout : Layout l
  other : Frame Nat → Nat → Bool
  shift : Frame Nat → Nat → Nat
  entry : ∀ {a} (_ : Cursor a l) (x y : a.D.Labels), a.shape x = a.shape y

namespace Setup
variable (s : Setup l)

def frame (q : Word l) (t : Nat) : Option (Frame Nat) :=
  inspect s.leg s.held (s.layout.bits q) s.policy [] 0 t

theorem frame_eq {q q' : Word l} {t : Nat} (e : s.layout.Before t q q') :
    s.frame q t = s.frame q' t :=
  causal _ _ _ _ _ _ _ _ fun j _ hj => e.bits_eq j (by omega)

theorem halted (q : Word l) (t u : Nat) (bad : s.frame q t = none) (le : t ≤ u) :
    s.frame q u = none :=
  stopped _ _ _ _ _ _ t _ bad le

def source (i : Cursor a l) (k : Fin a.m) (q : Word l) : Option (Frame Nat) :=
  (s.frame q (s.layout.time i k)).filter (fun f => decide (f.reads s.leg i.index))

theorem source_iff (i : Cursor a l) (k : Fin a.m) (q : Word l) (f : Frame Nat) :
    s.source i k q = some f ↔ s.frame q (s.layout.time i k) = some f ∧
      s.leg ≠ f.batch.held ∧ i.index ∈ f.roots := by
  simp [source,Frame.reads]

def Room (i : Cursor a l) (k : Fin a.m) (f : Frame Nat) (p : Shape N) :=
  4 ≤ N ∧ 0 < s.shift f i.index ∧ p.d ∣ s.shift f i.index ∧
  p.L = (a.D.n k+1)*s.shift f i.index ∧
  (p.orient (s.other f i.index)).v ≤ 2*N^93

instance (i : Cursor a l) (k : Fin a.m) (f : Frame Nat) (p : Shape N) :
    Decidable (s.Room i k f p) := by unfold Room; infer_instance

def safe (i : Cursor a l) (k : Fin a.m) (f : Frame Nat) (p : Shape N)
    (e : s.Room i k f p) : Safe a.D k :=
  Safe.ofSmall e.1 ⟨p,s.other f i.index,s.shift f i.index,e.2.1,e.2.2.1,e.2.2.2.1⟩ e.2.2.2.2

def test (i : Cursor a l) (k : Fin a.m) (q : Word l) (p : Shape N) :
    Option (Safe a.D k) :=
  (s.source i k q).bind fun f =>
    if e : s.Room i k f p then some (s.safe i k f p e) else none

theorem test_base (i : Cursor a l) (k : Fin a.m) (q : Word l) (p : Shape N)
    (c : Safe a.D k) (e : s.test i k q p = some c) : c.base = p := by
  obtain ⟨f,_,e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rw [← Option.some.inj e]; rfl
  · contradiction

theorem test_eq (i : Cursor a l) (k : Fin a.m) {q q' : Word l}
    (e : s.layout.Before (s.layout.time i k) q q') :
    s.test i k q = s.test i k q' := by
  unfold test source
  rw [s.frame_eq e]

/-- The shape remains unchanged on a skip. Otherwise the class of this
digit determines the child and whether to reverse the residual part. -/
def current (i : Cursor a l) (q : Word l) : Nat → Shape N
  | 0 => a.shape (i.label q)
  | t+1 =>
    let p := current i q t
    if ht : t < a.m then
      let k : Fin a.m := ⟨t,ht⟩
      (s.test i k q p).elim p fun c => c.child (i.label q k).fst
    else p

def pick (i : Cursor a l) (k : Fin a.m) (q : Word l) : Option (Safe a.D k) :=
  s.test i k q (s.current i q k.val)

theorem advance (i : Cursor a l) (k : Fin a.m) (q : Word l) :
    s.current i q (k.val+1) = (s.pick i k q).elim (s.current i q k.val)
      (fun c => c.child (i.label q k).fst) := by
  rw [current]
  simp only [k.isLt, ↓reduceDIte,pick]

theorem prefix_current (i : Cursor a l) (k : Fin a.m) {q q' : Word l}
    (e : s.layout.Before (s.layout.time i k) q q') (n : Nat) (le : n ≤ k.val) :
    s.current i q n = s.current i q' n := by
  induction n with
  | zero => exact s.entry i _ _
  | succ n ih =>
    let j : Fin a.m := ⟨n,by omega⟩
    have lt := s.layout.ordered i j k (by show n < k.val; omega)
    change s.current i q (j.val+1) = s.current i q' (j.val+1)
    rw [s.advance,s.advance]
    unfold pick
    rw [s.test_eq i j (e.mono (Nat.le_of_lt lt)),e i j lt]
    exact congrArg (fun p => (s.test i j q' p).elim p (fun c =>
      c.child (i.label q' j).fst)) (ih (by omega))

theorem prefix_pick (i : Cursor a l) (k : Fin a.m) {q q' : Word l}
    (e : s.layout.Before (s.layout.time i k) q q') :
    s.pick i k q = s.pick i k q' := by
  rw [pick,pick,s.test_eq i k e,s.prefix_current i k e _ (Nat.le_refl _)]

/-- Retain the entire local policy up through digit k. Fix the labels
of all other roots, but let this root's label vary over its full domain. -/
def history (i : Cursor a l) (k : Fin a.m) (q : Word l) : History a.D where
  pick j x := if j ≤ k then s.pick i j (i.replace q x) else none
  stable j x y e := by
    split
    · exact s.prefix_pick i j (s.layout.before_local i j q x y e)
    · rfl

theorem history_eq (i : Cursor a l) (k : Fin a.m) {q q' : Word l}
    (e : s.layout.Before (s.layout.time i k) q q') :
    s.history i k q = s.history i k q' := by
  unfold history
  congr 1
  funext j x
  split
  · rename_i le
    have early : s.layout.time i j ≤ s.layout.time i k := by
      by_cases eq : j = k
      · subst j; omega
      · exact Nat.le_of_lt (s.layout.ordered i j k (by omega))
    exact s.prefix_pick i j (Layout.Before.replace (e.mono early) i x)
  · rfl

theorem history_current (i : Cursor a l) (k : Fin a.m) (q : Word l)
    (x : a.D.Labels) (t : Nat) (le : t ≤ k.val+1) :
    (s.history i k q).current a.shape x t = s.current i (i.replace q x) t := by
  induction t with
  | zero =>
    rw [History.initial,current,Cursor.label_replace]
  | succ t ih =>
    let j : Fin a.m := ⟨t,by omega⟩
    have early : j ≤ k := by show t ≤ k.val; omega
    have eq : (s.history i k q).pick j x = s.pick i j (i.replace q x) :=
      ite_eq_left early
    change (s.history i k q).current a.shape x (j.val+1) =
      s.current i (i.replace q x) (j.val+1)
    rw [s.advance,← eq,Cursor.label_replace]
    cases e : (s.history i k q).pick j x with
    | none =>
      rw [History.skipped _ a.shape x j e]
      exact ih (by omega)
    | some c => exact History.selected _ a.shape x j c e

theorem fits (i : Cursor a l) (k : Fin a.m) (q : Word l) :
    (s.history i k q).Fits a.shape := by
  intro j x c h
  simp only [history] at h
  split at h
  · rename_i le
    rw [s.history_current i k q x j.val (by omega)]
    exact s.test_base i j _ _ c h
  · contradiction

end Setup
end ThinMatmul.ReaderPolicy
