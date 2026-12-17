import TiltFactoryGuard
import TiltFactoryOrder

/-! Price the modulus search on every retained prime and the finite
tabulation and serialization of all three sparse programs. The final
sum includes rejected common orders and visits to empty slots. -/
set_option autoImplicit false
set_option maxRecDepth 6800
set_option maxHeartbeats 1600000
set_option cleanup.letToHave false

namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open SmoothOrders SingleRun ShortListScale Cascade.Compile
open Sweep.Trial
variable {n L t C D N q s : ℕ}

def recordFee (C D N : ℕ) :=
  modulusFee (radius N) + fullLimit C D (8*N) + (radius N+32)

def pageLimit (C D N : ℕ) := ((8*N)^26+3) * recordFee C D N

theorem pageLimit_poly (C D : ℕ) : Poly (pageLimit C D) :=
  ((((Poly.constant 8).mul Poly.linear).power 26).add (Poly.constant 3)).mul
    (((modulus_poly radius_poly).add (pageFull_poly C D)).add
      (radius_poly.add (Poly.constant 32)))

private def pair {I x y k m : ℕ} (r : ℕ) (e : r = m) (v : Data I x y k m) :
    Σ z, Data I x y k z := ⟨r,cast (by rw [e]) v⟩

private theorem pair_eq {I x y k m : ℕ} (r : ℕ) (e : r = m) (v : Data I x y k m) :
    pair r e v = ⟨m,v⟩ := by subst r; rfl

namespace Paid
variable (h : Paid n t L) (hl : 184921 ≤ L) (j : Aspect n t)
  (M : ℕ) (hm : M^2 ≤ n) (d : ℕ) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (p : WideList.Parameters n (Φ n) q s d)
  (deg : Degree n L (catalogCost L (scaleCost L)) (D*n))
  (guard : 2^(n*q) ≤ 8*N)

def row (i : choices n) :
    let a := header h.large d L j.val M
    {z : (Σ m, Data a.I a.x a.y a.k m) × ℕ //
      z.1 = ((h.entry hl j M hm d hd hu).1.cell i) ∧ z.2 ≤ recordFee (scaleCost L) D N} := by
  let f := prime h.large hd hu j.val M (depth_guard p guard) L i
  let w := h.view hl j M hm d hd hu i
  have b := h.bounds hl j M hm d hd hu p deg guard i
  let r := w.price_direct b.1 b.2
  refine ⟨(pair f.out.1 f.ok r.val.1,f.out.2+r.val.2+(radius N+32)),?_,
    Nat.add_le_add_right (Nat.add_le_add f.paid r.property.2.1) _⟩
  rw [h.view_eq hl j M hm d hd hu i]
  dsimp only
  rw [pair_eq,r.property.1]
  rfl

def page :
    {out : Entry n × ℕ // out.1 = (h.entry hl j M hm d hd hu).1 ∧
      out.2 ≤ pageLimit (scaleCost L) D N} := by
  let a := header h.large d L j.val M
  let rows := h.row hl j M hm d hd hu p deg guard
  let z := Sweep.enumerate (primes n) (fun i => (rows i).val)
  let e : Entry n := ⟨a.I,a.x,a.y,a.k,z.1⟩
  refine ⟨(e,z.2),?_,?_⟩
  · have eq := fun i => (rows i).property.1
    have qt : z.1 = record (primes n) (fun i => ((h.entry hl j M hm d hd hu).1.cell i)) := by
      rw [show z = _ from Sweep.enumerate_eq (primes n) (fun i => (rows i).val)]
      exact congrArg (record (primes n)) (funext eq)
    let g := h.job j.val j.property M hm d hd hu
    let f := fun i => (emit hl hd hu g i hm (kits hl hd hu g i)).val
    have cell : (a.fill f).cell = fun i => ⟨a.modulus i,f i⟩ :=
      get_record (primes n) (fun i => (⟨a.modulus i,f i⟩ : Σ m, Data a.I a.x a.y a.k m))
    change z.1 = record (primes n) (a.fill f).cell at qt
    rw [cell] at qt
    exact congrArg (Entry.mk a.I a.x a.y a.k) qt
  · have low := (guarded_power p guard).2.2
    dsimp only [z]
    rw [Sweep.enumerate_eq]
    exact (sum_bounded (primes n).entries _ (fun i _ => (rows i).property.2)).trans
      (Nat.mul_le_mul_right _ (prime_count low))

end Paid
end ThinMatmul.BudgetTransfer.Flat.Tilt
