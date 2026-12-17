import Adaptive
import LiveBoard

/-! Certificates of tiled physical flows, exposing the entire board
and its exact update beneath every history. There is one renewal per
boundary, without an intervening permutation of roots. -/
namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
noncomputable section
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W D : Dots} {q : Plan s jobs F G} {z : Adaptive} {j : Job}
open PackedBranch.Parallel (capacity cash Split Mark)
open ReaderSwap (Digit rounded width)
open PackedHistory (Rank)
variable {P : Type} {t b c v : ℕ}
variable {k : ℕ} {e : Stamp} {es : List Stamp}
  {a : RunClock.Config} {u : Method (K hm) j}
open ReaderPolicy (TwoMoves choice)
open PackedHistory (History)
open ThinMatmul.Dyadic (Path)

open Interpolate (Reorders)

def ExactMethod (u : Method (K hm) j) : Prop :=
  (∃ (b : ℕ) (hn : 0 < b), ∃ hr c w, u = Method.first (K hm) hn hr c w) ∨
  (j.batch.held ≠ 0 ∧ ∃ (b : ℕ) (hn : 0 < b), ∃ hr c w, u = Method.last (K hm) hn hr c w) ∨
  (j.batch.held = 0 ∧ ∃ (b : ℕ) (hn : 0 < b), ∃ c, u = Method.held (K hm) hn c)

theorem exact_method (hm : 0 < m) (f : Fits a e j) :
    ∃ u : Method (K hm) j, Match a e u ∧ ExactMethod u := by
  obtain ⟨p,r,t⟩ := e
  obtain ⟨hr,hn⟩ := f.positive
  have count := f.count
  have width := f.width
  cases r with
  | false =>
    exact ⟨Method.first _ hn hr count width,
      ⟨f,.inl ⟨_,hn,hr,count,width,rfl⟩,rfl,rfl⟩,.inl ⟨_,hn,hr,count,width,rfl⟩⟩
  | true =>
    cases t with
    | false =>
      have ne : j.batch.held ≠ 0 := by rw [f.held];simp only;cases a.chooseZ p <;> decide
      exact ⟨Method.last _ hn hr count width,
        ⟨f,.inr (.inl ⟨_,hn,hr,count,width,rfl⟩),rfl,rfl⟩,
          .inr (.inl ⟨ne,_,hn,hr,count,width,rfl⟩)⟩
    | true =>
      exact ⟨Method.held _ hn count,
        ⟨f,.inr (.inr ⟨_,hn,count,rfl⟩),rfl,rfl⟩,.inr (.inr ⟨f.held,_,hn,count,rfl⟩)⟩

inductive Mapped (a : RunClock.Config) {n s : ℕ} {W : Dots} :
    List Stamp → List (List Stamp) →
      {k : ℕ} → {es : List Stamp} → {V : Dots} → Board s n k es V →
      {jobs : List Job} → {F G : Shapes s} → {q : Plan s jobs F G} →
        Flow (K hm) s W q V → Prop
  | done {V : Dots} {F G : Shapes s} {π : Fin s → Fin s} {perm : Reorders π}
      {eq : F = G ∘ π} (x : Board s n 0 [] V) (ret : Relabel V W) :
      Mapped a [] [] x (q:=.done π perm eq) (.done ret)
  | renew {k : ℕ} {es rs : List Stamp} {ws : List (List Stamp)} {V : Dots}
      {jobs : List Job} {F G : Shapes s} {q : Plan s jobs F G} {f : Flow (K hm) s W q V}
      (x : Board s n (k+1) es V)
      (next : Mapped a rs ws (fun i => Inventory.renew (x i)) f) :
      Mapped a [] (rs::ws) x f
  | fork {k : ℕ} {e : Stamp} {es rs : List Stamp} {ws : List (List Stamp)} {V : Dots}
      {j : Job} {jobs : List Job} {G : Shapes s} {u : Method (K hm) j}
      (x : Board s n k (e::es) V) (l : Layout s j)
      (tail : ∀ h, Plan s jobs (l.next h) G) (r : Match a e u) (method : ExactMethod u)
      {g : ∀ h, Flow (K hm) s W (tail h) ((play x l r).leave l h)}
      (children : ∀ h, Mapped a rs ws (advance x l h r) (g h)) :
      Mapped a (e::rs) ws x (q:=.fork l tail) (.fork (play x l r) g)

end
end ThinMatmul.LiveCap.Inventory
