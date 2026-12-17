import ThinMatmul.PanelLayouts

/-!
# Putting the blocks together

The vector selection depends only on the addition programs and digit
sets. A repeated read sends its vector once. At a given stored key all
layouts use the same input array and each layout receives at most one
vector. Results are combined by the signed recovery program itself.
-/

namespace ThinMatmul.Panel
open Lean.Grind ThinMatmul.DisjointRecovery ThinMatmul.Universal
universe u v w
variable {t d : Nat} {D I J : Type} {U : Type u} {V : Type v} {W : Type w}

def reads : Form I → List I
  | .zero => []
  | .read i => [i]
  | .add f g | .sub f g => reads f ++ reads g

theorem only_iff (P : I → Prop) (f : Form I) :
    only P f ↔ ∀ i ∈ reads f, P i := by
  induction f <;> simp [*, only, reads] <;> grind

theorem reads_cost (f : Form I) : (reads f).length ≤ f.cost + 1 := by
  induction f <;> simp only [reads, Form.cost, List.length_append, List.length_nil,
    List.length_cons] <;> omega

theorem linear_total [IntModule U] (l : List I) (X : I → J → U) (f : Form J) :
    linear (fun k => total l (fun i => X i k)) f = total l (fun i => linear (X i) f) := by
  induction f <;> simp only [linear, total_add, total_sub, total_zero, *]

/-- Digit masks for columns in a panel. Only distinct requests need
    the separation assumption. -/
def Separated (ss : List (Mask t)) : Prop :=
  0 < t ∧ (∀ S ∈ ss, 2 * card S = t) ∧
  ∀ S ∈ ss, ∀ T ∈ ss, S ≠ T → t ≤ 8 * card (diff S T)

variable [DecidableEq D] (hs : List (Word t D)) (ss : List (Mask t))

def select (h : Word t D) (k : Key t D) :=
  ss.find? fun S => decide (k ∈ reads (recover hs h S))

theorem select_read (sep : Separated ss) (h : Word t D) (S : Mask t) (hsS : S ∈ ss)
    (k : Key t D) (hk : k ∈ reads (recover hs h S)) :
    select hs ss h k = some S := by
  unfold select
  cases he : ss.find? _ with
  | none => exact False.elim ((List.find?_eq_none.mp he S hsS) (by simp [hk]))
  | some T =>
    have hT : T ∈ ss := List.mem_of_find?_eq_some he
    have tmp := List.find?_some he
    have hr : k ∈ reads (recover hs h T) := of_decide_eq_true tmp
    have uS := (only_iff _ _).mp (recover_uses hs h S) k hk
    have uT := (only_iff _ _).mp (recover_uses hs h T) k hr
    by_cases e : T = S
    · exact congrArg some e
    · exact False.elim (disjoint h T S k sep.1 (sep.2.1 T hT) (sep.2.1 S hsS)
        (sep.2.2 T hT S hsS e) uT uS)

variable [IntModule U] [IntModule V] [IntModule W]
  (μ : Biadditive U V W) (xs : List (Word d D))
  (C : Word t D → Mask d) (X : Word t D → Word d D → U)
  (Y : Word t D → Mask t → Key d D → V)

def route (k : Key t D) (h : Word t D) (c : Key d D) :=
  match select hs ss h k with
  | none => 0
  | some S => Y h S c

theorem route_read (sep : Separated ss) (h : Word t D) (S : Mask t) (hsS : S ∈ ss)
    (k : Key t D) (hk : k ∈ reads (recover hs h S)) :
    route hs ss Y k h = Y h S := by
  funext c
  simp [route, select_read hs ss sep h S hsS k hk]

def storedArray (k : Key t D) (i : Word d D) :=
  marginal hs (fun h => X h i) k

theorem recover_action (distinct : hs.Nodup) (h : Word t D) (hh : h ∈ hs)
    (S : Mask t) (r : Key d D) :
    linear (fun k => action μ xs (C h) (storedArray hs X k) (Y h S) r)
      (recover hs h S) =
    action μ xs (C h) (X h) (Y h S) r := by
  unfold action
  rw [linear_total xs (fun i k => if clip (C h) i = r then
    μ.apply (storedArray hs X k i) (Y h S (clip (compl (C h)) i)) else 0)]
  apply total_congr
  intro i _
  let f := fun z => if clip (C h) i = r then
      μ.apply z (Y h S (clip (compl (C h)) i)) else 0
  have hf : ∀ a b, f (a+b) = f a + f b := by
    intro a b
    unfold f
    split <;> simp only [μ.left, AddCommMonoid.zero_add]
  exact (through_form (recover hs h S) (marginal hs (fun g => X g i)) f hf).symm.trans
    (congrArg f (recover_correct hs distinct h hh S (fun g => X g i)))

/-- All requests are evaluated from the same layout outputs, one per key.
    The choice of vector per block and key is independent of the output row. -/
def assembled (h : Word t D) (S : Mask t) (r : Key d D) :=
  linear (fun k => layouts μ xs hs C (storedArray hs X k) (route hs ss Y k) h r)
    (recover hs h S)

/-- The many-layout shared computation returns the direct matrix-vector
    answer for every vector in every block, for any biadditive product. -/
theorem assembled_correct (distinct : hs.Nodup) (sep : Separated ss)
    (h : Word t D) (hh : h ∈ hs) (S : Mask t) (hsS : S ∈ ss) (r : Key d D) :
    assembled hs ss μ xs C X Y h S r = action μ xs (C h) (X h) (Y h S) r := by
  refine Eq.trans ?_ (recover_action hs μ xs C X Y distinct h hh S r)
  unfold assembled
  apply only_congr (P := fun k => k ∈ reads (recover hs h S))
  · exact (only_iff _ _).mpr (fun k hk => hk)
  · intro k hk
    rw [layouts_correct _ _ _ _ _ _ distinct h hh, route_read hs ss Y sep h S hsS k hk]

end ThinMatmul.Panel
