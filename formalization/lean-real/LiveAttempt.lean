import LiveMapped

namespace ThinMatmul.LiveCap.Inventory
open Population (ell r)
open ThinMatmul.Dyadic (level Pair)
open PackedBranch (Job Shapes Dots Plan Layout Pooled returned inputs outputs events events_spec)
open PackedBranch.Parallel (Flow Relabel Frame Method)
open IntegralAlgebra (K)
open IntegralAlgebra.VectorBranch
open Adaptive (cfg)
section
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

def methodFor (hm : 0 < m) (f : Fits a e j) :
    {u : Method (K hm) j // Match a e u ∧ ExactMethod u} := by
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

/-- Each comparison is over a bounded integer field of a job. -/
@[instance_reducible] def fitsTest (a : RunClock.Config) (e : Stamp) (j : Job) : Decidable (Fits a e j) := by
  apply decidable_of_iff ((2 ≤ e.1.u ∧ 0 < e.1.h) ∧ j.r = e.1.h ∧
    ReaderSwap.p e.2.1 (e.1.u-1) = j.p+1 ∧
    (if e.2.1 then (if e.2.2 then j.a+1 else j.c) else j.b) = (e.1.u-1)*j.r ∧
    j.batch.held = (if e.2.2 then
      (if e.2.1 then 0 else if a.chooseZ e.1 then 2 else 1)
      else (if a.chooseZ e.1 then 1 else 2)) ∧
    j.sw = xor (xor (a.chooseZ e.1) e.2.1) e.2.2)
  · exact ⟨fun p => ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2⟩,
      fun p => ⟨p.valid,p.stride,p.count,p.width,p.held,p.turn⟩⟩

attribute [local instance] fitsTest

abbrev Checked (hm : 0 < m) (a : RunClock.Config) (W : Dots)
    (rs : List Stamp) (ws : List (List Stamp)) (q : Plan s jobs F G)
    (x : Board s n ws.length (rs ++ ws.flatten) V) :=
  {f : Flow (K hm) s W q V // Routed.Ready n f ∧ Mapped a rs ws x f}

/-- A history tree for the actual ordered jobs. Tests use the clock,
the active shared widths and the final financing inequalities. -/
def attempt (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots) :
    (fuel : ℕ) → (rs : List Stamp) → (ws : List (List Stamp)) →
    {jobs : List Job} → {F G : Shapes s} → {V : Dots} → (q : Plan s jobs F G) →
    (x : Board s n ws.length (rs ++ ws.flatten) V) →
    Option (Checked hm a W rs ws q x)
  | 0,_,_,_,_,_,_,_,_ => none
  | _+1,[],[],_,_,_,V,.done _ _ _,x =>
    if fit : ∀ i, W i ≤ V i then
      some ⟨.done (Relabel.inclusion fit),trivial,.done x _⟩
    else none
  | _+1,[],[],_,_,_,_,_,_ => none
  | fuel+1,[],rs::ws,_,_,_,_,q,x =>
    (attempt hm hn a W fuel rs ws q (fun i => renew (x i))).map
      fun f => ⟨f.val,f.property.1,.renew x f.property.2⟩
  | fuel+1,e::rs,ws,_,_,_,_,@Plan.fork _ j _ _ l tail,x =>
    if stamp : Fits a e j then
    if small : j.p+1 ≤ n^2 then
    if hi : ∀ i, (x j.batch.held).w i ≤ n^94 then
      let r := (methodFor hm stamp).property.1
      let later := fun h => attempt hm hn a W fuel rs ws (tail h) (advance x l h r)
      if ok : ∀ h, (later h).isSome then
        let g := fun h => (later h).get (ok h)
        some ⟨.fork (play x l r) (fun h => (g h).val),
          ⟨play_ready x l r hn small hi,fun h => (g h).property.1⟩,
          .fork x l tail r (methodFor hm stamp).property.2 (fun h => (g h).property.2)⟩
      else none
    else none
    else none
    else none
  | _+1,_::_,_,_,_,_,_,_,_ => none

end
end ThinMatmul.LiveCap.Inventory
