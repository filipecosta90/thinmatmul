import RamPortOutput
import StraightSourceDebitProject

/-! The three register banks of every projected batch have a bit
representation. Their numbering recovers exactly the intended frame. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain
open GroupedRect.Combine GroupedCopies IntegerGates IntegralList
open WordRAM.Flat.Registers Cascade.Compile
variable {n q C d t L u v D N : ℕ} {ρ : ℝ}

def Entry.wired (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (room : q ≤ u*v) :
    WordRAM.Flat.Registers.Three ((E.integer h hn hc p).batch u v room).1 (registerWidth n (E.I^t) (E.x^t) (E.y^t) (E.k^t) u v) := by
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
  exact register_pass E.modulus generated law.1 coef.1 coef.2 hn p.many fit room

def postLimit (D N : ℕ) :=
  let m := limit D N
  let z := space m + m
  let w := (3*N^3000+1)*WordRAM.Flat.Registers.base m m m m m m+32
  792*(w+512*z+1)*(z+1)^2

theorem post_poly (D : ℕ) : Poly (postLimit D) := by
  have m : Poly (limit D) := Poly.linear.power _
  have z := (space_poly m).add m
  have b : Poly (fun N => WordRAM.Flat.Registers.base (limit D N) (limit D N) (limit D N) (limit D N) (limit D N) (limit D N)) :=
    (Poly.constant _).mul ((((((m.add m).add m).add m).add m).add m).add (Poly.constant _))
  have w := ((((Poly.constant 3).mul (Poly.linear.power 3000)).add (Poly.constant 1)).mul b).add
    (Poly.constant 32)
  exact ((Poly.constant 792).mul ((w.add ((Poly.constant 512).mul z)).add (Poly.constant 1))).mul
    ((z.add (Poly.constant 1)).power 2)

def Entry.wireFee (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (p : WideList.Parameters n (Φ n) q t d)
    (room : q ≤ u*v) : ℕ :=
  WordRAM.Flat.Registers.Three.fee (E.wired h hn hc p room)

def Book.wireFee (b : Book n) (h : b.Valid C L ρ) (large : Φ n ≤ q) (arrays : q ≤ u*v) : ℕ :=
  let i := select h.large q large
  (b.row i).wireFee (h.rows i) h.large h.time (parameters h.large large) arrays

theorem numbered_limit (g : Realized n q L ρ (catalogCost L C)) (arrays : q ≤ u*v)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (hn : 513 ≤ n) (large : Φ n ≤ q)
    (vis : receipt g arrays)
    (post : WordRAM.Flat.Registers.Three (g.batch u v arrays).1
      (registerWidth n g.F.I g.F.x g.F.y g.F.k u v)) :
    post.fee ≤ postLimit D N := by
  have cp : 0 ≤ catalogCost L C := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨ca,_,⟨a,e⟩,⟨x,y,k⟩,⟨l,t⟩,r,s,z⟩ := Guarded.bounded g deg lo hi cp large room hu hv arrays
  have fr := footprint (B:=(g.batch u v arrays).1) (from_receipt g arrays vis)
    ca x y k t l a e r s z
  have up : limit D N ≤ space (limit D N) + limit D N := Nat.le_add_left ..
  have fe := post.bound (r.trans up) (s.trans up) (z.trans up)
    (fr.trans (Nat.le_add_right _ _))
  have sm := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_mul_of_pos_left q (show 0 < n by omega))).trans room
  have hit : (indices n).length ≤ N^3000 := by
    simpa [indices] using (common_limit (C:=C) hn large sm).1
  apply fe.trans
  unfold registerWidth postLimit WordRAM.Flat.Registers.base
  dsimp only
  gcongr


end ThinMatmul.BudgetTransfer.Flat
