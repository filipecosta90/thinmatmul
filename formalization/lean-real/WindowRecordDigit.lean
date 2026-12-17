import WindowRecordTotal
import IntegerKernelActual
import WindowRecipe

/-! Apply the coordinate evaluator to the two actual mixed-radix
placements of a routed reader. Each position is charged once per
expression in construction order. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200
namespace ThinMatmul.IntegralAlgebra.Recover
open VectorBranch Modular
open PackedBranch (Job)
open PackedBranch.Parallel (Method)
open LiveCap.Inventory (ExactMethod)
attribute [local instance high] wired
variable {m N P n s : ℕ} {hm : 0 < m} {j : Job}

abbrev Tariff := Bool → ℕ → ℕ → ℕ

def digits (n N : ℕ) (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) (place : Tariff) :
    (Numbers m × Numbers m) × ℕ :=
  let y := priced (n^29) N (before z w (j.b+j.r)) (after z w (lenY j))
    (rightExpr z h w) (place false)
  let b := priced (n^29) N (before z w (j.b+j.r+j.a)) (after z w (lenZ j))
    (outExpr z h w) (place true)
  ((y.1,b.1),y.2+b.2)

def rowNumbers (p : Page m × Page m) := (p.1.coordinates,p.2.coordinates)

def legal (n N : ℕ) (z : Method (K hm) j) (h : ExactMethod z) (w : ℕ) :=
  (∀ i k, (rightExpr z h w i k).Safe N (n^29)) ∧
  (∀ i k, (outExpr z h w i k).Safe N (n^29))

theorem digits_ok (hn : 513 ≤ n) (large : n^29+1 ≤ N) (small : m ≤ N)
    (z : Method (K hm) j) (h : ExactMethod z) (tiny : j.p+1 ≤ n^2)
    (w : ℕ) (fit : Routed.Fits P (n^29) z w)
    (place : Tariff) (hp : ∀ b i k, place b i k ≤ N) :
    (digits n N z h w place).1 = rowNumbers (tables z w) ∧
    (digits n N z h w place).2 ≤ pageLimit P N + pageLimit P N ∧
    legal n N z h w := by
  have shape : ReaderSwap.p z.second z.n*j.r = j.b+j.c+j.a := by rw [z.count,j.size]
  have ly := local_size z w (j.b+j.r) (lenY j) (by
    simp only [lenY,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ j.b,shape]
    ring)
  have lz := local_size z w (j.b+j.r+j.a) (lenZ j) (by
    simp only [lenZ,ite_true,Bool.false_eq_true,ite_false]
    rw [Nat.mul_add _ (j.b+j.r) j.a,Nat.mul_add _ j.b j.r,shape]
    ring)
  have sy := (Nat.mul_le_mul_right _ (Nat.le_add_right _ j.a)).trans fit.2
  have hy (y : SrcY z w) (x : DstY z w) : Bound (2^(n^29)) (right z w y x) := by
    rw [right_eq]
    exact (fit.1 y.1).1 y.2 x
  have hz (y : SrcZ z w) (x : DstZ z w) : Bound (2^(n^29)) (out z w y x) := by
    rw [out_eq]
    exact (fit.1 y.1).2 y.2 x
  obtain ⟨ys,zs⟩ := expr_size z h w hn tiny
  have yr := priced_ok (before z w (j.b+j.r)) (after z w (lenY j)) _ hy
    (rightExpr z h w) (right_eval z h w) ly sy small (Nat.le_of_succ_le large)
    (fun i k => (ys i k).trans large) _ (hp false)
  have zr := priced_ok (before z w (j.b+j.r+j.a)) (after z w (lenZ j)) _ hz
    (outExpr z h w) (out_eval z h w) lz fit.2 small (Nat.le_of_succ_le large)
    (fun i k => (zs i k).trans large) _ (hp true)
  exact ⟨congrArg₂ Prod.mk yr.1 zr.1,Nat.add_le_add yr.2.1 zr.2.1,yr.2.2,zr.2.2⟩

abbrev Rates (r : Recipe hm) := Fin r.job.batch.s → Tariff

def Recipe.tabulate (r : Recipe hm) (n N : ℕ) (h : ExactMethod r.method)
    (p : Rates r) : List (Numbers m × Numbers m) × ℕ :=
  let a := List.ofFn fun i => digits n N r.method h (r.widths i) (p i)
  (a.map Prod.fst,(a.map Prod.snd).sum + 8*r.job.batch.s)

def pairLimit (s P N : ℕ) := s*(pageLimit P N + pageLimit P N)+8*s

theorem Recipe.tabulated (r : Recipe hm) (hn : 513 ≤ n) (large : n^29+1 ≤ N)
    (small : m ≤ N) (h : ExactMethod r.method) (tiny : r.job.p+1 ≤ n^2)
    (fit : r.Fits s n P) (p : Rates r) (hp : ∀ a b i k, p a b i k ≤ N) :
    (r.tabulate n N h p).1 = r.emit.map rowNumbers ∧
    (r.tabulate n N h p).2 ≤ pairLimit s P N ∧
    ∀ a, legal n N r.method h (r.widths a) := by
  have q (a) := digits_ok hn large small r.method h tiny (r.widths a) (fit.2 a) (p a) (hp a)
  refine ⟨?_,?_,fun a => (q a).2.2⟩
  · simp only [tabulate,emit,List.map_ofFn,Function.comp_def]
    exact congrArg List.ofFn (funext fun a => (q a).1)
  · dsimp only [tabulate,pairLimit]
    refine Nat.add_le_add ((Cascade.Compile.sum_bounded _ _ (K:=pageLimit P N+pageLimit P N)
      ?_).trans (Nat.mul_le_mul_right _ (List.length_ofFn.le.trans fit.1))) (Nat.mul_le_mul_left _ fit.1)
    intro v hv
    obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hv
    exact (q a).2.1

end ThinMatmul.IntegralAlgebra.Recover
