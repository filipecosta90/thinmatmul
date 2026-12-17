import WindowRecordCharge
import KernelCostActual

/-! Pay for each mixed-radix address pair, every class scan, and
the signed reader arithmetic before evaluating a coefficient on
residues. The additional 128 primitive operations cover the five
Euclidean splits, the branch test and the dimension arithmetic. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Recover.Radix
open Modular VectorBranch
open PackedBranch (Job)
open PackedBranch.Parallel (Method capacity cash)
open LiveCap.Inventory (ExactMethod)
attribute [local instance high] wired
variable {m n N U : ℕ} {hm : 0 < m} {j : Job}

def incoming (z : Method (K hm) j) (w : ℕ) (L : Bool → ℕ) :=
  L false * cash z.second false z.n w + L true * cash z.second true z.n w

def scanY (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (i : Fin (incoming z w (lenY j))) (k : Fin ((j.b+j.r)*capacity z.second z.n w)) :
    Expr m × ℕ :=
  let x := oldLookup z w (j.b+j.r) k
  let y := newPort z w (lenY j) i
  let c := (Charge.make z h w).1 y x.1
  (c.raw.instr,x.2+c.ops+128)

def scanZ (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (i : Fin (incoming z w (lenZ j))) (k : Fin ((j.b+j.r+j.a)*capacity z.second z.n w)) :
    Expr m × ℕ :=
  let x := oldLookup z w (j.b+j.r+j.a) k
  let y := newPort z w (lenZ j) i
  let c := (Charge.make z h w).2 y x.1
  (c.raw.instr,x.2+c.ops+128)

theorem scanY_ok (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (hn : 513 ≤ N) (sm : j.p+1 ≤ N^2)
    (i : Fin (incoming z w (lenY j))) (k : Fin ((j.b+j.r)*capacity z.second z.n w)) :
    (scanY z h w i k).1 = rightExpr z h w ((after z w (lenY j)).symm i)
      ((before z w (j.b+j.r)).symm k) ∧ (scanY z h w i k).2 ≤ visits N := by
  have x := oldLookup_ok z w (j.b+j.r) k sm
  constructor
  · dsimp only [scanY]
    exact (Charge.right_exact z h w _ _).trans
      (congrArg₂ (rightExpr z h w) (newPort_eq ..) x.1)
  exact Nat.add_le_add_right (Nat.add_le_add x.2
    (((Charge.make z h w).1 _ _).paid.trans (Charge.work_bound z hn sm))) _

theorem scanZ_ok (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    (hn : 513 ≤ N) (sm : j.p+1 ≤ N^2)
    (i : Fin (incoming z w (lenZ j))) (k : Fin ((j.b+j.r+j.a)*capacity z.second z.n w)) :
    (scanZ z h w i k).1 = outExpr z h w ((after z w (lenZ j)).symm i)
      ((before z w (j.b+j.r+j.a)).symm k) ∧ (scanZ z h w i k).2 ≤ visits N := by
  have x := oldLookup_ok z w (j.b+j.r+j.a) k sm
  constructor
  · dsimp only [scanZ]
    exact (Charge.out_exact z h w _ _).trans
      (congrArg₂ (outExpr z h w) (newPort_eq ..) x.1)
  exact Nat.add_le_add_right (Nat.add_le_add x.2
    (((Charge.make z h w).2 _ _).paid.trans (Charge.work_bound z hn sm))) _

def both (n N U : ℕ) (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) :
    (Numbers m × Numbers m) × ℕ :=
  let y := chargePage (n^29) N U (scanY z h w)
  let b := chargePage (n^29) N U (scanZ z h w)
  ((y.1,b.1),y.2+b.2)

theorem both_ok (n N U : ℕ) (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ)
    {D : ℕ} (hn : 513 ≤ D) (sm : j.p+1 ≤ D^2) :
    let a := both n N U z h w
    let b := Recover.digits n N z h w (fun _ _ _ => visits D * U)
    a.1 = b.1 ∧ a.2 ≤ b.2 := by
  have y := chargePage_ok (n^29) N U (visits D) (scanY z h w) (before z w (j.b+j.r))
    (after z w (lenY j)) (rightExpr z h w) (scanY_ok z h w hn sm)
  have t := chargePage_ok (n^29) N U (visits D) (scanZ z h w) (before z w (j.b+j.r+j.a))
    (after z w (lenZ j)) (outExpr z h w) (scanZ_ok z h w hn sm)
  exact ⟨congrArg₂ Prod.mk y.1 t.1,Nat.add_le_add y.2 t.2⟩

def active (n N U : ℕ) (r : Recipe hm) (h : ExactMethod r.method) :
    List (Numbers m × Numbers m) × ℕ :=
  let a := List.ofFn fun i => both n N U r.method h (r.widths i)
  (a.map Prod.fst,(a.map Prod.snd).sum + 8*r.job.batch.s)

theorem active_ok (n N U : ℕ) (r : Recipe hm) (h : ExactMethod r.method)
    {D : ℕ} (hn : 513 ≤ D) (sm : r.job.p+1 ≤ D^2) :
    let a := active n N U r h
    let b := r.tabulate n N h (fun _ _ _ _ => visits D * U)
    a.1 = b.1 ∧ a.2 ≤ b.2 := by
  have e (i) := both_ok n N U r.method h (r.widths i) hn sm
  simp only [active,Recipe.tabulate,List.map_ofFn,Function.comp_def]
  exact ⟨congrArg List.ofFn (funext fun i => (e i).1),
    Nat.add_le_add_right (ofFn_mono _ _ fun i => (e i).2) _⟩

end ThinMatmul.IntegralAlgebra.Recover.Radix
