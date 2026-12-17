import WindowRecordClass

/-! A generic page processor whose entry constructor returns its own
operation counter. Its charge is bounded by that of a page with fixed
entry tariff without needing a bound on unused port numbers. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1200000
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open Modular BudgetTransfer.AlgebraDots
open SmoothOrders (orders)
open PackedBranch (Job)
open PackedBranch.Parallel (Method capacity cash)
open VectorBranch.Routed (Old)
open Cascade.Compile (Poly)
attribute [local instance high] wired
variable {m u v B N : ℕ} {hm : 0 < m} {j : Job} {X Y : Type}

def oldLookup (z : Method (K hm) j) (w L : ℕ) (i : Fin (L*capacity z.second z.n w)) :
    Old z.second z.n w L × ℕ :=
  let x := split i
  let y := split (u:=(z.n+1)*ReaderSwap.p z.second z.n) (v:=w) x.2
  let a := tag z.pos (split y.1)
  ((x.1,a.1,y.2),a.2)

theorem oldLookup_ok (z : Method (K hm) j) (w L : ℕ)
    (i : Fin (L*capacity z.second z.n w)) (sm : j.p+1 ≤ N^2) :
    (oldLookup z w L i).1 = (Recover.before z w L).symm i ∧
    (oldLookup z w L i).2 ≤ classFee (N^2*N^2) := by
  constructor
  · simp only [oldLookup,tag_eq,← oldPort_eq,oldPort]
  · have h : ReaderSwap.p z.second z.n ≤ N^2 := z.count.le.trans sm
    have t : z.n+1 ≤ N^2 := (ReaderSwap.apart z.pos).trans_le h
    exact class_le z.pos _ (Nat.mul_le_mul t h)

def visits (N : ℕ) := classFee (N^2*N^2) + N^30 + 128

theorem visits_poly : Poly visits := by
  have a := Poly.linear
  have c := Poly.constant
  have d := (a.power 2).mul (a.power 2)
  have p := (c 16).mul ((d.add d).add (c 1))
  have o := (d.mul ((d.mul (c 6)).add (c 6))).add (c 1)
  have b := (d.mul (c 5)).add (c 1)
  exact (((((((p.add o).add b).add b).add d).add (c 8)).add (a.power 30)).add (c 128))

def chargePage (B N U : ℕ) (p : Fin v → Fin u → Expr m × ℕ) : Numbers m × ℕ :=
  let T := Digits.table (orders m)
  let rows := List.ofFn fun i => List.ofFn fun j =>
    let e := p j i
    (decodeWith B T e.1, e.1.total N B + e.2*U + 12)
  (rows.map (List.map Prod.fst),
    (rows.map (fun r => (r.map Prod.snd).sum + 8)).sum+8+Digits.tableCost (orders m))

theorem ofFn_mono {k : ℕ} (a b : Fin k → ℕ) (h : ∀ x, a x ≤ b x) :
    (List.ofFn a).sum ≤ (List.ofFn b).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    exact Nat.add_le_add (h _) (ih _ _ fun i => h i.succ)

def Cheaper (a b : Numbers m × ℕ) : Prop := a.1 = b.1 ∧ a.2 ≤ b.2

theorem chargePage_ok (B N U D : ℕ) (p : Fin v → Fin u → Expr m × ℕ)
    (x : X ≃ Fin u) (y : Y ≃ Fin v) (q : Y → X → Expr m)
    (ok : ∀ j i, (p j i).1 = q (y.symm j) (x.symm i) ∧ (p j i).2 ≤ D) :
    Cheaper (chargePage B N U p) (priced B N x y q (fun _ _ => D*U)) := by
  simp only [Cheaper,chargePage,priced,measure,List.map_ofFn,Function.comp_def,(ok _ _).1]
  refine ⟨trivial,Nat.add_le_add_right (Nat.add_le_add_right (ofFn_mono _ _ ?_) 8) _⟩
  intro i
  refine Nat.add_le_add_right (ofFn_mono _ _ ?_) _
  intro j
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (ok j i).2) _) _

end ThinMatmul.IntegralAlgebra.Recover.Radix
