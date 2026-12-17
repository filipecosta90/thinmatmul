import PowerConnect

/-! A complete comparison and numbering pass at every selected modulus. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option exponentiation.threshold 4096
set_option maxRecDepth 5000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders IntegralPlain
open WordRAM.Flat.Registers Cascade.Compile
variable {n q C d t L u v D N b : ℕ} {ρ : ℝ}

theorem fits_modulus (C D : ℕ) (hn : 513 ≤ n) (large : Φ n ≤ q)
    (room : 2^q ≤ N) : dim n ≤ regBound C D N := by
  have big : 3000 ≤ ⌈overhead C⌉₊ := by
    have t : (3000:ℝ) ≤ overhead C := by
      unfold overhead
      linarith [(allow (3*C+2)).1, Nat.cast_nonneg (α:=ℝ) (3*C+2)]
    exact_mod_cast t.trans (Nat.le_ceil _)
  have le : 2^(3000*q) ≤ N^3000 := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left room _
  have lim := (Aspect.Scale.room_cost hn large).2.2.1.trans le
  have lim' := Nat.pow_le_pow_right ((Nat.two_pow_pos _).trans_le room)
    (show 3000 ≤ sourceDegree D C by rw [sourceDegree_eq];omega)
  unfold regBound
  omega

def Entry.joined (E : Entry n) (h : E.Valid d C L ρ)
    (hn : 513 ≤ n) (hc : 2*(3*C+2+1) ≤ n) (hk : 10504 ≤ L)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1) (p : WideList.Parameters n (Φ n) q t d)
    (deg : Degree n L (catalogCost L C) (D*n)) (room : 2^(n*q) ≤ N)
    (hu : u ≤ N) (hv : v ≤ N) (arrays : q ≤ u*v)
    (short : ∀ j, (E.cell j).2.u ≤ regBound C D N ∧ (E.cell j).2.v ≤ regBound C D N)
    (names : ∀ j, NamedRaw (regBound C D N) t (((E.generated h hn hc p j).2 u v arrays).1)) :
    let G := E.integer h hn hc p
    let a := E.wired h hn hc p arrays
    {w : Wiring (G.batch u v arrays).1 (wiringCost n (regBound C D N)) //
      w.frameOf a = WordRAM.Flat.frame G.list (G.batch u v arrays).1 ∧
        w.visits a ≤ connectBound C D N} := by
  let B := regBound C D N
  have small := (guarded_power p room).1
  have sizes := E.base_power h hn hc hk lo hi p deg room
  have ht : 2304*t ≤ B := by
    have tN := (guarded_power p room).2.1
    unfold B regBound; omega
  have raw (j : choices n) : emittedSize (E.generated h hn hc p j) arrays ≤ B :=
    (E.source_size h hn hc hk lo hi p deg room hu hv arrays j).trans (Nat.le_add_left _ _)
  have specs (j : choices n) := (E.cell j).2.reg_guard hn hc p h.fits (E.modulus_le h hn p j)
    (h.data j) room hu hv sizes (short j).1 (short j).2
  have hp (j : choices n) : (E.generated h hn hc p j).1.products ≤ B :=
    (specs j).2.2.2.2.2.2.2.2.2.2.2.2
  have m (j : choices n) : E.modulus j ≤ B :=
    (E.modulus_le h hn p j).trans (fits_modulus C D hn p.many small)
  have up : N^D ≤ B := by unfold B regBound;omega
  let w := E.connect h hn hc p arrays names ht raw (sizes.1.trans up)
    (sizes.2.1.trans up) ((Nat.pow_le_pow_left (le_min_iff.mp h.fits.fits).1 t).trans
      (sizes.2.1.trans up)) m hp
  have cost := connection_limit (E.build h hn hc hk lo hi p) arrays deg room hu hv lo hi hn p.many
    (E.visits_up h hn hc hk lo hi p arrays)
  dsimp only [Entry.build] at cost
  exact ⟨w,cost w (E.wired h hn hc p arrays)⟩

end ThinMatmul.BudgetTransfer.Flat
