import LiveTables
import SeedTemplate

/-! The header fixes every dimension and extension ring. All remaining
input is local to one prime and consists of ordinary integer tables. -/
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000
namespace ThinMatmul.BudgetTransfer.Flat
open ShortListScale SmoothOrders SingleRun RunLoans IntegerChoice
variable {n d N L C : ℕ} {ρ : ℝ}
namespace Header
variable (h : Header n)

def modulus := get (primes n) h.moduli
abbrev Program (p : choices n) := Data h.I h.x h.y h.k (h.modulus p)

def fill (g : ∀ p, h.Program p) : Entry n :=
  ⟨h.I,h.x,h.y,h.k,record (primes n) (fun j => ⟨h.modulus j,g j⟩)⟩

structure Exact (d L : ℕ) (ρ : ℝ) : Prop where
  fits : Fits h.I h.x h.y h.k
  origin : ∃ a : Three n d 0, DimensionsAt ρ L a ∧ h.I = actualCopies L a ∧
    h.x = final L a 1 ∧ h.y = final L a 2 ∧ h.k = final L a 0 ∧
    h.modulus = IntegralPlain.chosen a

theorem filled (e : h.Exact d L ρ) (g : ∀ p, h.Program p) (v : ∀ p, (g p).Valid n d C) :
    (h.fill g).Valid d C L ρ := by
  have eq : (h.fill g).cell = fun i => ⟨h.modulus i,g i⟩ :=
    get_record (primes n) (fun i => (⟨h.modulus i,g i⟩ : Σ m, Data h.I h.x h.y h.k m))
  refine ⟨e.fits,?_,?_⟩
  · intro p
    rw [eq]
    exact v p
  · obtain ⟨a,t,s,w⟩ := e.origin
    refine ⟨a,t,s,w.1,w.2.1,w.2.2.1,?_⟩
    funext j
    rw [Entry.modulus,eq]
    exact congrFun w.2.2.2 j

end Header

def scaleCost (L : ℕ) := 2*(7*L+10267+2) + 2*(2*(36*1001+120100)+8)

theorem local_rows (hl : 184921 ≤ L) : AdaptiveRows L (scaleCost L) := by
  apply LiveChart.rows_replay LiveChart.Front.crossing
  · omega
  · unfold scaleCost; omega
  · unfold scaleCost; omega

theorem scale_le (L : ℕ) : 20002 ≤ scaleCost L := by unfold scaleCost;omega

theorem description (hn : 513 ≤ n) (d L : ℕ) (j : Fin (n+1)) :
    metadata hn d L j =
      let a := script hn d j
      ⟨actualCopies L a, final L a 1,final L a 2,final L a 0,record (primes n) (IntegralPlain.chosen a)⟩ := by
  unfold metadata
  dsimp only
  rw [side_eq,side_eq,side_eq]

theorem from_script (hl : 184921 ≤ L) (hn : 513 ≤ n)
    (hd : Φ n ≤ d) (hu : d ≤ n^5) (j : Fin (n+1))
    (paid : CoreResult L (script hn d j))
    (est : DimensionsAt ρ L (script hn d j))
    (fin : ∀ i, (plans (script hn d j) i).financed 29 L n d)
    (fit : final L (script hn d j) 0 ≤ min (final L (script hn d j) 1)
      (final L (script hn d j) 2)) :
    let h := metadata hn d L j
    h.Exact d L ρ ∧ ∀ p, ∃ w : h.Program p, w.Valid n d (scaleCost L) := by
  have hn' : 0<n := by omega
  let z := Adaptive.zero (binary j n n)
  let a := script hn d j
  have bound := (tilt_area (z:=z) hn hd hu (le_trans (by decide : 10504 ≤ 184921) hl) paid fin).2.2
  have amt : n*Population.r n*Population.ell n ≤ d := by rw [Nat.mul_assoc]; exact hd
  obtain ⟨b,make⟩ := local_rows hl (hn:=hn) z paid amt hu
  have sf : Fits (actualCopies L a) (final L a 1) (final L a 2) (final L a 0) :=
    ⟨b.positive,est.pos 0,fit⟩
  obtain ⟨spec,cap,price,_⟩ := order_code a hn (by simp) amt hu
  rw [description]
  dsimp only
  constructor
  · refine ⟨sf,a,est,rfl,rfl,rfl,rfl,?_⟩
    exact get_record _ _
  intro p
  obtain ⟨reader,v,bits⟩ := make p _ _ (spec p) (cap p) (price p)
  have room : Packed.space L n d ≤ actualCopies L a * (final L a 1 * final L a 2) *
      2^(tiltBits n d (z.M n)+2*Φ n) := by
    rw [← Nat.mul_assoc,Nat.mul_comm _ (2^_)]
    apply RunLoans.tilt_padded hn hu _ bound
    unfold reservation
    rw [Nat.mul_add,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have hc : 2*(7*L+10267+2) ≤ scaleCost L := Nat.le_add_right _ _
  have size : widePad n d 0 ≤
      Real.exp ((scaleCost L:ℝ)*Φ n) := by
    have e := pad_le (d:=d) (M:=0) hn' (scale_le L)
    simpa only [padLimit,ite_true] using e
  obtain ⟨u,ok⟩ := b.seed_with (spec p) reader hc (le_min_iff.mp fit).1 room
    (Nat.two_pow_pos _) size v bits
  obtain ⟨bands,eq⟩ := RationalStop.seed u
  let f : FixedSeed n d (actualCopies L a) (final L a 1) (final L a 2) (final L a 0)
      (scaleCost L) (IntegralPlain.chosen a p) := ⟨u,ok,bands,eq⟩
  change ∃ g : Data (actualCopies L a) (final L a 1) (final L a 2) (final L a 0)
      (get (primes n) (record (primes n) (IntegralPlain.chosen a)) p), g.Valid n d (scaleCost L)
  rw [get_record]
  exact ⟨Number.extract f,Number.valid f⟩

end ThinMatmul.BudgetTransfer.Flat
