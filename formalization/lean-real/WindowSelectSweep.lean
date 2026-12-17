import SeedInvoice

/-! Measured replay of the cached selector. A fork tabulates its
children once. The check, the charge fold and any later reads of the
selected restriction all share that same dependent array. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
set_option cleanup.letToHave false
namespace ThinMatmul.LiveCap.Inventory.Meter
open PackedBranch (Job Shapes Dots Plan Layout)
open PackedBranch.Parallel (Flow Relabel)
open IntegralAlgebra (K)
variable {m n d s : ℕ} {hm : 0 < m} {jobs : List Job} {F G : Shapes s}
  {V W : Dots} {q : Plan s jobs F G} {a : RunClock.Config}

attribute [local instance] fitsTest

/-- One dispatch, arm and shape probes, then at most one pass over the
three banks. Powers through exponent 94 are charged at unit products. -/
def inspect (s : ℕ) := 128+6*s
/-- Store a tagged child, advance the exposed coordinates and read
the entry during the fit and cost passes. -/
def link (s : ℕ) := 16+8*s

def sweep (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots) :
    (fuel : ℕ) → (rs : List Stamp) → (ws : List (List Stamp)) →
    {jobs : List Job} → {F G : Shapes s} → {V : Dots} → (q : Plan s jobs F G) →
    (x : Board s n ws.length (rs ++ ws.flatten) V) →
    Option (Checked hm a W rs ws q x) × ℕ
  | 0,_,_,_,_,_,_,_,_ => (none,1)
  | _+1,[],[],_,_,_,V,.done _ _ _,x =>
    if fit : ∀ i, W i ≤ V i then
      (some ⟨.done (Relabel.inclusion fit),trivial,.done x _⟩,inspect s)
    else (none,inspect s)
  | _+1,[],[],_,_,_,_,_,_ => (none,1)
  | fuel+1,[],rs::ws,_,_,_,_,q,x =>
    let t := sweep hm hn a W fuel rs ws q (fun i => renew (x i))
    (t.1.map (fun f => ⟨f.val,f.property.1,.renew x f.property.2⟩),inspect s + t.2)
  | fuel+1,e::rs,ws,_,_,_,_,@Plan.fork _ j _ _ l tail,x =>
    if stamp : Fits a e j then
    if small : j.p+1 ≤ n^2 then
    if hi : ∀ i, (x j.batch.held).w i ≤ n^94 then
      let r := (methodFor hm stamp).property.1
      let table := Memo.freeze (fun h => sweep hm hn a W fuel rs ws (tail h) (advance x l h r))
      let later := fun h => (table.read h).1
      let bill := inspect s + (List.ofFn fun h => link s + (table.read h).2).sum
      if ok : ∀ h, (later h).isSome then
        let g := fun h => (later h).get (ok h)
        (some ⟨.fork (play x l r) (fun h => (g h).val),
          ⟨play_ready x l r hn small hi,fun h => (g h).property.1⟩,
          .fork x l tail r (methodFor hm stamp).property.2 (fun h => (g h).property.2)⟩,bill)
      else (none,bill)
    else (none,inspect s)
    else (none,inspect s)
    else (none,inspect s)
  | _+1,_::_,_,_,_,_,_,_,_ => (none,1)

theorem sweep_eq (hm : 0 < m) (hn : 513 ≤ n) (a : RunClock.Config) (W : Dots)
    (fuel : ℕ) (rs : List Stamp) (ws : List (List Stamp))
    (q : Plan s jobs F G) (x : Board s n ws.length (rs ++ ws.flatten) V) :
    (sweep hm hn a W fuel rs ws q x).1 = once hm hn a W fuel rs ws q x := by
  induction fuel generalizing jobs F G V rs ws with
  | zero => rfl
  | succ fuel ih =>
    cases rs with
    | nil =>
      cases ws with
      | nil =>
        cases q with
        | fork | sort => rfl
        | done => rw [sweep,once];split <;> rfl
      | cons => simp only [sweep,once,ih]
    | cons =>
      cases q with
      | done | sort => rfl
      | fork l tail =>
        simp only [sweep,once,Memo.read_eq]
        split <;> [skip;rfl]
        split <;> [skip;rfl]
        split <;> [skip;rfl]
        simp only [ih]
        split <;> rfl

end ThinMatmul.LiveCap.Inventory.Meter
