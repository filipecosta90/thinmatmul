import SeedRuntime

/-! The metered sweep shares all computed orders. Its output contains
the very same integer tables as the unmetered implementation. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 4500
namespace ThinMatmul.BudgetTransfer.Flat.Sweep
open ShortListScale SmoothOrders SingleRun
variable {n d M L N t : ℕ} {A B : Type}

def collect (h : Fin n → A × ℕ) : Table n A × ℕ :=
  let values := List.ofFn h
  (⟨values.map Prod.fst,by simp [values]⟩,(values.map Prod.snd).sum)

theorem collect_eq (h : Fin n → A × ℕ) :
    collect h = (tab (fun i => (h i).1),((List.finRange n).map fun i => (h i).2).sum) := by
  simp [collect,tab,List.map_ofFn,Function.comp_def,← List.ofFn_eq_map]

def enumerate (s : Schedule A) (h : A → B × ℕ) :=
  collect (n:=s.size) (fun i => h (s.entries.get i))

theorem enumerate_eq (s : Schedule A) (h : A → B × ℕ) :
    enumerate s h = (record s (fun i => (h i).1),(s.entries.map fun i => (h i).2).sum) := by
  unfold enumerate
  rw [collect_eq]
  refine Prod.ext rfl ?_
  simp only [← List.ofFn_eq_map,Schedule.size]
  have e := congrArg (List.map (fun i => (h i).2)) (List.ofFn_get s.entries)
  rw [List.map_ofFn] at e
  exact congrArg List.sum e

def measure (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) : Header n × ℕ :=
  let a := script hn d j
  let zs := enumerate (primes n) (fun p => issue (lengthAt n a.lists) n (2^maxBits n) p.val)
  (⟨actualCopies L a,sideLength L a 1,sideLength L a 2,sideLength L a 0,zs.1⟩,zs.2)

theorem measure_eq (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) :
    measure hn d L j = (metadata hn d L j,cost (script hn d j)) := by
  simp only [measure,enumerate_eq,issue_eq]
  rfl

def attach (h : Header n × ℕ) (data : ∀ p, h.1.Program p) : Entry n × ℕ :=
  (h.1.fill data,h.2)

theorem attach_eq {h : Header n × ℕ} {a : Header n} {m : ℕ} (e : h = (a,m))
    (data : ∀ p, a.Program p) : attach h (cast (congrArg (fun y : Header n × ℕ => ∀ p, y.1.Program p) e.symm) data) = (a.fill data,m) := by
  subst h
  rfl


open Cascade.Compile.Guarded (Shelf)
variable (g : Input n t L N)

def page (j : Aspect n t) (i : PageIndex n N) :=
  let e := measure_eq g.ready.large (depth i) L j.val
  attach (measure g.ready.large (depth i) L j.val)
    (cast (congrArg (fun y : Header n × ℕ => ∀ p, y.1.Program p) e.symm) (fun p => (g.get j i p).val))

theorem page_eq (j : Aspect n t) (i : PageIndex n N) :
    page g j i = (g.materialize j i,cost (script g.ready.large (depth i) j.val)) :=
  attach_eq (measure_eq g.ready.large (depth i) L j.val) (fun p => (g.get j i p).val)

def pages (j : Aspect n t) : Pages n N × ℕ :=
  let zs := collect (page g j)
  (⟨zs.1⟩,zs.2)

theorem pages_eq (j : Aspect n t) : pages g j =
    (g.table j,((List.finRange (pageCount n N)).map
      (fun i => cost (script g.ready.large (depth i) j.val))).sum) := by
  simp only [pages,collect_eq,page_eq]; rfl

def block (j : Aspect n t) : Shelf n N (scaleCost L) L × ℕ :=
  let zs := pages g j
  (⟨zs.1,Grid.point n j.val,by simp only [zs,pages_eq]; exact g.label j⟩,zs.2)

theorem block_eq (j : Aspect n t) : (block g j).1 = g.shelf j :=
  Subtype.ext (congrArg Prod.fst (pages_eq g j))

def station :=
  let xs := (aspectList n t).map (block g)
  (xs.map Prod.fst,(xs.map Prod.snd).sum)

theorem station_eq : (station g).1 = g.strips := by
  simp only [station,Input.strips,List.map_map,Function.comp_def,block_eq]

end ThinMatmul.BudgetTransfer.Flat.Sweep
