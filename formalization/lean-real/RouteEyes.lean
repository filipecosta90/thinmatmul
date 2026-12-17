import Adaptive
import RouteTracks
import ChainRouteAxis
namespace ThinMatmul.LiveCap.Inventory
open ThinMatmul.Dyadic (Pair)
open PackedBranch (Job Shapes Dots Layout Plan)
open PackedBranch.Parallel (Method Flow Split)
open LiveChart (First chooseDeck weave peel classes token Token deckRow Keeps split_at keeps_iff)
open MultiState (Shape scheduled)
open IntegralAlgebra (K)
open Adaptive (cfg)
open PackedHistory (Rank History Policy Batch)
noncomputable section
variable {n d m s k I : ℕ} {hm : 0 < m} {A V W : Dots} {F G : Shapes s}
  {full pre es rs ts : List Stamp} {e : Stamp} {z : Adaptive}
  {j : Job} {u : Method (K hm) j} {x : Board s n k (full ++ ts) A}
  {y : Board s n k ((e::es) ++ ts) V}

open ReaderPolicy.Shared (axis)
open LiveChart (chosen_at chosen_held chosen_other useSecond)
open PackedBranch.Parallel.Test (raw turned Raw)
open scoped Classical

structure Eyes (x : Board s n k (full ++ ts) A) (I : ℕ) where
  wait : Waiting I x
  deck : Deck s full
  M : Fin s → ℕ
  U : Bool → Fin s → ℕ

def see (v : Fin I) (a : Register x 2) (b : Register x 1) (M : Fin s → ℕ)
    (z : Adaptive) : Eyes x I where
  wait := (v,a.1,b.1,chooseDeck z s full b.2.1 a.2.1)
  deck := chooseDeck z s full a.2.1 b.2.1
  M := M
  U w := if w then a.2.2 else b.2.2

def Stable (a : Layout s j) (t : ℕ) (w : Bool) (d g : Eyes x I) :=
  d.wait = g.wait ∧ Keeps (omitted a) t d.deck g.deck ∧ d.U (!w) = g.U (!w) ∧
  (∀ l, d.U w (a.split.pos (.inr l)) = g.U w (a.split.pos (.inr l))) ∧
  ∀ l, d.M (a.split.pos (.inr l)) = g.M (a.split.pos (.inr l))


theorem stable_two (a : Layout s j) (eq : full = pre ++ e :: es)
    (yes : useSecond z e = true)
    (i j : Fin I) (d d' : Register x 2) (g g' : Register x 1) (M N : Fin s → ℕ) :
    Stable a pre.length true (see i d g M z) (see j d' g' N z) ↔
    i = j ∧ Tracks a pre.length d d' ∧ g = g' ∧ a.split.last M = a.split.last N := by
  have k := chosen_held eq (omitted a) d.2.1 g.2.1 d'.2.1 g'.2.1 yes
  simp only [Stable,see,Bool.not_true, Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
  rw [Prod.ext_iff (x:=g) (y:=g'),Prod.ext_iff (x:=g.2) (y:=g'.2),funext_iff (f:=a.split.last M)]
  unfold Tracks
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _ ∧ ∀ l, M (a.split.pos (.inr l)) = N (a.split.pos (.inr l))
  tauto

theorem stable_one (a : Layout s j) (eq : full = pre ++ e :: es)
    (yes : useSecond z e = false)
    (i j : Fin I) (d d' : Register x 2) (g g' : Register x 1) (M N : Fin s → ℕ) :
    Stable a pre.length false (see i d g M z) (see j d' g' N z) ↔
    i = j ∧ Tracks a pre.length g g' ∧ d = d' ∧ a.split.last M = a.split.last N := by
  have k := chosen_other eq (omitted a) d.2.1 g.2.1 d'.2.1 g'.2.1 yes
  simp only [Stable,see,Bool.not_false, Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
  rw [Prod.ext_iff (x:=d) (y:=d'),Prod.ext_iff (x:=d.2) (y:=d'.2),funext_iff (f:=a.split.last M)]
  unfold Tracks
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _ ∧ _ ∧ _ ∧ ∀ l, M (a.split.pos (.inr l)) = N (a.split.pos (.inr l))
  tauto

namespace Inside
variable {y₀ : Board s n k (rs ++ ts) V}

def eyes (b : Inside z x rs y₀) (v : First I V F) :=
  see v.val.1 (b.record 2 v.val.2.1) (b.record 1 v.val.2.2.1) v.val.2.2.2 z

def rawLive (w : Bool) (v t l : ℕ) (M : Fin s → ℕ) : Raw s :=
  (v,if w then t else l,if w then l else t,M)

theorem raw_one (sw : Bool) (v t l : ℕ) (M : Fin s → ℕ)
    (held : j.batch.held = if sw then 1 else 2) :
    turned sw (v,t,l,M) = rawLive (axis j.batch) v t l M := by
  cases sw <;> simp [turned,PackedBranch.Parallel.Test.reverse,rawLive,axis,held]

theorem raw_two (sw : Bool) (v t l : ℕ) (M : Fin s → ℕ)
    (held : j.batch.held = if sw then 2 else 1) :
    turned sw (v,l,t,M) = rawLive (axis j.batch) v t l M := by
  cases sw <;> simp [turned,PackedBranch.Parallel.Test.reverse,rawLive,axis,held]

theorem raw_at (b : Inside z x rs y₀) (v : First I V F)
    (eq : full = pre ++ e::es) (yes : useSecond z e = axis j.batch)
    (live : 0 ≠ j.batch.held)
    (p : Fin (V j.batch.held)) (i : ℕ) (l : ℕ) (M : Fin s → ℕ)
    (h : raw v.val = rawLive (axis j.batch) i p.val l M) :
    (b.eyes v).M = M ∧
    (b.eyes v).U (axis j.batch) = (b.record j.batch.held p).2.2 ∧
    ∀ t, (deckRow _ (b.eyes v).deck t)[pre.length]? =
      (deckRow _ (b.record j.batch.held p).2.1 t)[pre.length]? := by
  unfold eyes
  unfold axis at *
  generalize j.batch.held = k at *
  fin_cases k
  · exact (live rfl).elim
  · have e : v.val.2.2.1 = p := Fin.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1
    refine ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2,?_,?_⟩
    · subst p; rfl
    · intro t;subst p;dsimp only [see];rw [chosen_at eq,yes];rfl
  · have e : v.val.2.1 = p := Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1
    refine ⟨(Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2,?_,?_⟩
    · subst p; rfl
    · intro t;subst p;dsimp only [see];rw [chosen_at eq,yes];rfl


theorem eyes_stable {y₁ : Board s n k (rs ++ ts) V} {y₂ : Board s n k (es ++ ts) W}
    (c : Inside z x rs y₁) (d : Inside z x es y₂)
    (a : Layout s j) (eq : full = pre ++ e::es)
    (v : First I V F) (w : First I W G)
    (off : ∀ i, i ≠ j.batch.held → ∀ p t, c.record i p = d.record i t ↔ p.val = t.val)
    (yes : useSecond z e = axis j.batch)
    (live : 0 ≠ j.batch.held)
    (p : Fin (V j.batch.held)) (q : Fin (W j.batch.held))
    (i i' : Fin I) (l l' : ℕ) (M N : Fin s → ℕ)
    (src : raw v.val = rawLive (axis j.batch) i.val p.val l M)
    (dst : raw w.val = rawLive (axis j.batch) i'.val q.val l' N) :
    Stable a pre.length (axis j.batch) (c.eyes v) (d.eyes w) ↔
      i = i' ∧ Tracks a pre.length (c.record j.batch.held p) (d.record j.batch.held q) ∧
      l = l' ∧ a.split.last M = a.split.last N := by
  unfold axis at *
  unfold eyes
  generalize j.batch.held = k at *
  simp only [raw,rawLive,Prod.mk.injEq] at src dst
  have iv := Fin.ext src.1
  have iw := Fin.ext dst.1
  subst i i'
  obtain ⟨_,u₁,u₂,rfl⟩ := src
  obtain ⟨_,v₁,v₂,rfl⟩ := dst
  fin_cases k
  · exact (live rfl).elim
  · have ep : v.val.2.2.1 = p := Fin.ext u₂
    have eq' : w.val.2.2.1 = q := Fin.ext v₂
    subst p q
    exact (stable_one a eq yes _ _ _ _ _ _ _ _).trans
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        ((off 2 (by decide) _ _).trans (by rw [u₁,v₁];rfl)) Iff.rfl)))
  · have ep : v.val.2.1 = p := Fin.ext u₁
    have eq' : w.val.2.1 = q := Fin.ext v₁
    subst p q
    exact (stable_two a eq yes _ _ _ _ _ _ _ _).trans
      (and_congr Iff.rfl (and_congr Iff.rfl (and_congr
        ((off 1 (by decide) _ _).trans (by rw [u₂,v₂];rfl)) Iff.rfl)))

end Inside
end
end ThinMatmul.LiveCap.Inventory
