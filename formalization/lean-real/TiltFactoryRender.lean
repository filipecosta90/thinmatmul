import TiltFactoryJobs
import TiltFactoryBody

/-! Render physical addresses using the repaid side lengths. The
noncomputational final-dimension formula is confined to proofs. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2200000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Tilt
open IntegralAlgebra SmoothOrders SingleRun ShortListScale
open PackedBranch.Parallel (Flow)
open RunLoans
variable {n d L M : ℕ} {hn : 513 ≤ n} {j : Fin (n+1)}
  (hl : 184921 ≤ L) (hd : Φ n ≤ d) (hu : d ≤ n^5)
  (g : Marks hn d L j M) (i : choices n)

private def bare {I x y k m : ℕ} (a b c : ℕ) (hx : a = x) (hy : b = y)
    (hk : c = k) (v : View I x y k m) : Data I x y k m :=
  let w : View I a b c m := cast (by rw [hx,hy,hk]) v
  cast (by rw [hx,hy,hk]) w.withoutMasks.extract

private theorem bare_eq {I x y k m : ℕ} (a b c : ℕ) (hx : a = x) (hy : b = y)
    (hk : c = k) (v : View I x y k m) :
    bare a b c hx hy hk v = v.withoutMasks.extract := by
  subst a b c
  rfl

def render (u : Kits hl hd hu g i) :
    Data (actualCopies L (trace hn d j M)) (final L (trace hn d j M) 1)
      (final L (trace hn d j M) 2) (final L (trace hn d j M) 0)
      (IntegralPlain.chosen (trace hn d j M) i) :=
  let a := trace hn d j M
  let pick : Flow.Crop.Selector (K (code (hn:=hn) (j:=j) (M:=M) hd hu i).1) :=
    LiveCap.Inventory.select (code (j:=j) (hn:=hn) (M:=M) hd hu i).1 hn (choice j M)
  let v := relay pick u.1 u.2 (2^(tiltBits n d M+2*Φ n)) (room hl hd hu g i)
  let r : View (actualCopies L a) (sideLength L a 1) (sideLength L a 2) (sideLength L a 0)
      (IntegralPlain.chosen a i) := cast (by simp only [side_eq]; rfl) v
  cast (by simp only [side_eq]; rfl) r.withoutMasks.extract

theorem render_valid (hm : M^2 ≤ n) (u : Kits hl hd hu g i) :
    (render hl hd hu g i u).WideValid n d (scaleCost L) M ∧
      (render hl hd hu g i u).tests = [] := by
  let a := trace hn d j M
  let v := u.1.view u.2 (2^(tiltBits n d M+2*Φ n)) (room hl hd hu g i)
  have eq : render hl hd hu g i u = v.withoutMasks.extract :=
    bare_eq _ _ _ (side_eq L a 1) (side_eq L a 2) (side_eq L a 0) v
  rw [eq]
  refine ⟨?_,v.withoutMasks_tests⟩
  have bound := (tilt_area (z:=choice j M) hn hd hu
    (le_trans (by decide : 10504 ≤ 184921) hl) g.paid g.fin).2.2
  have cap : Packed.space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) *
      2^(tiltBits n d M+2*Φ n) := by
    rw [← congrArg (tiltBits n d) (choice_eq j hm),← Nat.mul_assoc,Nat.mul_comm _ (2^_)]
    apply RunLoans.tilt_padded (a:=a) hn hu _ bound
    unfold reservation
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have hc : 2*(7*L+10267+2) ≤ scaleCost L := Nat.le_add_right _ _
  exact u.1.direct u.2 (by omega) (room hl hd hu g i) hc
    (le_min_iff.mp g.fit).1 cap (Nat.two_pow_pos _) le_rfl

def header (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) (M : ℕ) : Header n :=
  let a := trace hn d j M
  ⟨actualCopies L a,sideLength L a 1,sideLength L a 2,sideLength L a 0,
    record (primes n) (IntegralPlain.chosen a)⟩

theorem header_eq (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) (M : ℕ) :
    header hn d L j M =
      let a := trace hn d j M
      ⟨actualCopies L a, final L a 1,final L a 2,final L a 0,record (primes n) (IntegralPlain.chosen a)⟩ := by
  unfold header
  dsimp only
  rw [side_eq,side_eq,side_eq]

def emit (hm : M^2 ≤ n) (u : Kits hl hd hu g i) :
    {w : (header hn d L j M).Program i // w.WideValid n d (scaleCost L) M ∧ w.tests = []} := by
  rw [header_eq]
  dsimp only
  unfold Header.Program Header.modulus
  dsimp only
  rw [get_record]
  exact ⟨render hl hd hu g i u,render_valid hl hd hu g i hm u⟩

end ThinMatmul.BudgetTransfer.Flat.Tilt
