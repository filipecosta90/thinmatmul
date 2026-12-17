import LiveAttempt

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


/-- Store a complete fan once before checking it, keeping each rank's
dependent index as a tag. Reading the table needs a single array access. -/
structure Memo {k : ℕ} {B : Fin k → Type} (f : ∀ i, B i) where
  data : Array ((i : Fin k) × B i)
  len : data.size = k
  at_rank : ∀ i : Fin k, data[i.val]'(len.symm ▸ i.isLt) = ⟨i,f i⟩

namespace Memo
variable {k : ℕ} {B : Fin k → Type} {f : ∀ i, B i}

def freeze (f : ∀ i, B i) : Memo f where
  data := Array.ofFn (fun i => (⟨i,f i⟩ : (i : Fin k) × B i))
  len := by simp
  at_rank i := by simp

def read (t : Memo f) (i : Fin k) : B i :=
  let a := t.data[i.val]'(t.len.symm ▸ i.isLt)
  let e : a.fst = i := congrArg Sigma.fst (t.at_rank i)
  e ▸ a.snd

@[simp] theorem read_eq (t : Memo f) (i : Fin k) : t.read i = f i := by
  have aux (v : Sigma B) (eq : v = ⟨i,f i⟩) :
      ((show v.fst = i from congrArg Sigma.fst eq) ▸ v.snd : B i) = f i := by cases eq; rfl
  exact aux _ (t.at_rank i)

end Memo

attribute [local instance] fitsTest

def once (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots) :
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
    (once hm hn a W fuel rs ws q (fun i => renew (x i))).map
      fun f => ⟨f.val,f.property.1,.renew x f.property.2⟩
  | fuel+1,e::rs,ws,_,_,_,_,@Plan.fork _ j _ _ l tail,x =>
    if stamp : Fits a e j then
    if small : j.p+1 ≤ n^2 then
    if hi : ∀ i, (x j.batch.held).w i ≤ n^94 then
      let r := (methodFor hm stamp).property.1
      let table := Memo.freeze (fun h => once hm hn a W fuel rs ws (tail h) (advance x l h r))
      let later := table.read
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


variable {rs : List Stamp} {ws : List (List Stamp)}

theorem once_eq (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots)
    (fuel : ℕ) (rs : List Stamp) (ws : List (List Stamp))
    (q : Plan s jobs F G) (x : Board s n ws.length (rs ++ ws.flatten) V) :
    once hm hn a W fuel rs ws q x = attempt hm hn a W fuel rs ws q x := by
  induction fuel generalizing jobs F G V rs ws with
  | zero => rfl
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil => cases q <;> rfl
      | cons => simp only [once,attempt,ih]
    | cons =>
      cases q with
      | done => rfl
      | sort => rfl
      | fork l tail =>
        simp only [once,attempt,Memo.read_eq,ih]

end
end ThinMatmul.LiveCap.Inventory
