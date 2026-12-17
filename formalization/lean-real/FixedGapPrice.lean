import RamIntegerSource
import RamSignedProgram

/-! A certificate for construction and use of the exact deployment.
The rate is chosen before the gap, independently of the lane count
and of the underlying alphabet. -/
set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1100000
namespace ThinMatmul.WordRAM
open Real Cascade Filter
open PackedRam (width lanes lanes_pos blocks)
variable {A B γ : ℝ} {d e f h t N D j W C : ℕ}
variable {U : Type} [AddCommGroup U] {l : List (Digit U)}

def IntegerSource.Billed (src : IntegerSource) (D t d f : ℕ) (u : Kit C) (time L : ℕ) : Prop :=
  ∃ v, src.plans.backend u.a u.b u.c (D*(u.a*u.c)) = some v ∧
    v.P.Correct ∧ Tape.read v.tape = some u.body ∧
    let fee := src.fee u.a u.b u.c
    (v.charge fee fee)^2 ≤ 4^t*(d*f) ∧ v.charge fee fee + time ≤ L

theorem Graded.invoice (src : Graded) (ht : 2*(j+0+4) ≤ t)
    (o : Orders A B γ d e f h t N D (3^j * 2^0))
    (logs : ⌈logb 2 (N:ℝ)⌉₊ ≤ 2*root d t)
    (serve : ∀ g, 0 < g → g ≤ h → src.Active j (request d e f g t D))
    {valid : Valid l} {u : Kit C}
    (hit : build src.plans.backend.issue valid W h C D t d e f = some u)
    {time L : ℕ} (deadline : ∀ z ≤ 1*(u.a*u.c)^t, z + time ≤ L) :
    src.parameters.Billed D t d f u time L := by
  unfold IntegerSource.Billed
  rw [src.fee_eq,src.plans_eq]
  let g := lanes h (lengthBits 0 l)
  obtain ⟨good,price⟩ := serve g (lanes_pos ..) (small_groups o.win.hh _)
  change src.fee (root d t) (root e t) (root (blocks f g) t) ≤
    3^j*(required d f g t)^j at price
  obtain ⟨a,b,c⟩ := built_at hit
  change u.c = root (blocks f g) t at c
  have use := selected hit
  change (request d e f g t D).run src.plans.backend.issue = some u.body at use
  simp only [request,← a,← b,← c] at good use
  obtain ⟨v,found,ok,wd⟩ := good
  rw [Request.run,Backend.issue,found] at use
  refine ⟨v,found,ok,use,?_⟩
  let fee := src.fee u.a u.b u.c
  change v.emit.width u.a u.b u.c ≤ D*(u.a*u.c) at wd
  have wd' : v.emit.width u.a u.b u.c ≤ D*required d f g t :=
    wd.trans (by rw [a,c]; exact le_rfl)
  have low := (required_bound o.hd o.hf (show 0 < g from lanes_pos ..) o.power).1
  have high := o.large.trans low
  have access : fee ≤ setupCap (3^j) (required d f g t) j 0 N := by
    unfold fee setupCap
    rw [a,b,c,pow_zero,mul_one]
    exact price
  have paid := half_bill (G:=3^j) (j:=j) (k:=0) v o.hd o.hf (show 0 < g from lanes_pos ..)
    ht o.large logs wd' fee fee access access
  refine ⟨paid,deadline _ ?_⟩
  have cover := polylog_cap (G:=3^j) (j:=j) (k:=0) (logs.trans (Nat.mul_le_mul_left 2 low))
  conv_rhs => rw [one_mul,a,c]
  exact v.amortize wd' (lt_of_lt_of_le (by unfold Named.price;positivity) high)
    (access.trans cover) (access.trans cover) high (by omega)

end ThinMatmul.WordRAM
