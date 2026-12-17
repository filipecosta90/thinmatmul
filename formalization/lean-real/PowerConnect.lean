import PowerPortBound
import CompactPage
import RamPortPrice
import RegPrices

/-! Construction and charge from raw algebra gates to numbered integer gates.
The comparison cost uses actual structural names for the input operands. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain
open WordRAM.Flat.Registers Cascade.Compile
variable {n q C d t L u v D N b : ℕ} {ρ : ℝ}

def Entry.connect (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (room : q ≤ u*v)
    (names : ∀ j, NamedRaw b t (((E.generated h hn hc p j).2 u v room).1))
    (ht : 2304*t ≤ b) (raw : ∀ j, emittedSize (E.generated h hn hc p j) room ≤ b)
    (hi : E.I^t ≤ b) (hx : E.x^t ≤ b) (hk : E.k^t ≤ b)
    (hm : ∀ j, E.modulus j ≤ b) (hp : ∀ j, (E.generated h hn hc p j).1.products ≤ b) :
    Wiring ((E.integer h hn hc p).batch u v room).1 (wiringCost n b) := by
  let generated := fun j => (E.cell j).2.sourceCode hn hc p h.fits
    (E.modulus_le h hn p j) (h.data j)
  have law : (∀ j, 0 < E.modulus j ∧ E.modulus j ≤ dim n) ∧
      ∀ (e : choices n → ℕ) (H : ℕ), (∀ j, e j ≤ H) →
        let c := Select.coefficients E.modulus e
        (∑ j, ((E.modulus j ^ e j : ℕ):ℤ)*c j = 1) ∧
          ∀ j, (c j).natAbs ≤ 2^(28*Population.ell n + 2*(commonBits n * H)) := by
    obtain ⟨a,_,_,_,_,_,eq⟩ := h.origin
    have w := order_code a hn (by simp) (roots p).1 (roots p).2
    rw [eq]
    exact ⟨fun j => ⟨(w.1 j).1,w.2.1 j⟩,w.2.2.2⟩
  have coef := law.2 (fun j => (generated j).1.exponent) _ (fun j => (generated j).1.power)
  have fit := le_min (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 t)
      (Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).2 t)
  have heq : E.integer h hn hc p =
      IntegerCode.assemble E.modulus generated law.1 coef.1 coef.2 hn p.many fit := by rfl
  rw [heq]
  exact wiring_pass E.modulus generated law.1 coef.1 coef.2 hn p.many fit room
    names ht raw hi hx hk hm hp

noncomputable def connectBound (C D N : ℕ) :=
  postPrice (N^3000) (regBound C D N) (space (limit D N)+limit D N)

theorem connect_poly (C D : ℕ) : Poly (connectBound C D) :=
  let l : Poly (limit D) := Poly.linear.power _
  postPrice_poly (Poly.linear.power _) (regBound_poly C D) ((space_poly l).add l)

theorem connection_limit (g : Realized n q L ρ (catalogCost L C)) (arrays : q ≤ u*v)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (hn : 513 ≤ n) (large : Φ n ≤ q)
    (vis : receipt g arrays)
    (w : Wiring (g.batch u v arrays).1 (wiringCost n (regBound C D N)))
    (a : WordRAM.Flat.Registers.Three (g.batch u v arrays).1
      (registerWidth n g.F.I g.F.x g.F.y g.F.k u v)) :
    w.frameOf a = WordRAM.Flat.frame g.F.list ((g.batch u v arrays).1) ∧
      w.visits a ≤ connectBound C D N := by
  have cp : 0 ≤ catalogCost L C := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨ca,_,⟨a₁,e⟩,⟨x,y,k⟩,⟨l,t⟩,r,s,z⟩ := Guarded.bounded g deg lo hi cp large room hu hv arrays
  have fr := footprint (B:=(g.batch u v arrays).1) (from_receipt g arrays vis)
    ca x y k t l a₁ e r s z
  have up : limit D N ≤ space (limit D N) + limit D N := Nat.le_add_left ..
  have sm := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_left q (show 0 < n by omega))).trans room
  have hit : (indices n).length ≤ N^3000 := by
    simpa [indices] using (common_limit (C:=C) hn large sm).1
  exact postPrice_bound w a (r.trans up) (s.trans up) (z.trans up)
    (fr.trans (Nat.le_add_right _ _)) hit

end ThinMatmul.BudgetTransfer.Flat
