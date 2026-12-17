import TrialPage

/-! Enumerate the exact moduli, in the order of the stored prime list.
Rebuild the same header so that the original payloads still typecheck. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
open SmoothOrders SingleRun ShortListScale Population Cascade.Compile
variable {n N L : ℕ}

variable {t : ℕ}

def pageFee (N : ℕ) := ((8*N)^26+3)*modulusFee (radius N)

theorem pageFee_poly : Poly pageFee :=
  ((((Poly.constant 8).mul Poly.linear).power 26).add (Poly.constant 3)).mul
    (modulus_poly radius_poly)

def bill (hn : 513 ≤ n) (i : PageIndex n N) (L : ℕ) (j : Fin (n+1)) :=
  ((primes n).entries.map fun b => (forPrime (L:=L) hn i j b).out.2).sum

theorem bill_le (hn : 513 ≤ n) (i : PageIndex n N) (L : ℕ) (j : Fin (n+1)) :
    bill hn i L j ≤ pageFee N := by
  have small := (room hn (depthIndex i).property (page_budget hn i)).1
  have num : (primes n).entries.length ≤ (8*N)^26+3 := by
    simp only [primes,IntegralPlain.indices,Finset.length_sort,Finset.card_univ,Fintype.card_coe]
    rw [SmoothOrders.choices,Nat.primesLE_eq_filter_range]
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]
    exact Nat.add_le_add_right (Nat.pow_le_pow_left small 26) 3
  exact (sum_bounded _ _ (fun p _ => (forPrime (L:=L) hn i j p).paid)).trans
    (Nat.mul_le_mul_right _ num)

def measure (hn : 513 ≤ n) (i : PageIndex n N) (L : ℕ) (j : Fin (n+1)) : Header n × ℕ :=
  let a := script hn (depth i) j
  let zs := enumerate (primes n) (fun p => (forPrime (L:=L) hn i j p).out)
  (⟨actualCopies L a,sideLength L a 1,sideLength L a 2,sideLength L a 0,zs.1⟩,zs.2)

theorem measure_eq (hn : 513 ≤ n) (i : PageIndex n N) (L : ℕ) (j : Fin (n+1)) :
    measure hn i L j = (metadata hn (depth i) L j,bill hn i L j) := by
  simp only [measure,enumerate_eq,Run.ok,metadata,Header.modulus,get_record]
  rfl

open Cascade.Compile.Guarded (Shelf)
variable (g : Input n t L N)

def page (j : Aspect n t) (i : PageIndex n N) :=
  let e := measure_eq g.ready.large i L j.val
  attach (measure g.ready.large i L j.val)
    (cast (congrArg (fun y : Header n × ℕ => ∀ p, y.1.Program p) e.symm) (fun p => (g.get j i p).val))

theorem page_eq (j : Aspect n t) (i : PageIndex n N) :
    page g j i = (g.materialize j i,bill g.ready.large i L j.val) :=
  attach_eq (measure_eq g.ready.large i L j.val) (fun p => (g.get j i p).val)

def pages (j : Aspect n t) : Pages n N × ℕ :=
  let zs := collect (page g j)
  (⟨zs.1⟩,zs.2)

theorem pages_eq (j : Aspect n t) : pages g j =
    (g.table j,((List.finRange (pageCount n N)).map
      (fun i => bill g.ready.large i L j.val)).sum) := by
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



theorem station_cost (g : Input n t L N) : (station g).2 ≤ 2*(8*N).log2 * pageFee N := by
  have hn := g.ready.large
  have fee (j : Aspect n t) : (block g j).2 ≤ pageCount n N * pageFee N := by
    simp only [block,pages_eq]
    exact (sum_bounded _ _ (fun i _ => bill_le hn i L j.val)).trans (by rw [List.length_finRange])
  simp only [station,List.map_map,Function.comp_def]
  refine (sum_bounded _ _ (fun j _ => fee j)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (aspect_num n t)).trans
    (scale_rows (by omega) N))

end ThinMatmul.BudgetTransfer.Flat.Sweep.Trial
