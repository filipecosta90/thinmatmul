import PowerClock

/-! Five integers suffice at a fixed gap. The only other field is a
proposition. Execution needs no catalog, literal, layout or comparison
oracle. The time estimate charges the construction on every invocation. -/
set_option autoImplicit false
set_option maxRecDepth 6600
set_option maxHeartbeats 1100000
namespace ThinMatmul.WordRAM
open Real Cascade Filter
open PackedRam (width)
open Cascade.Compile
variable {A B X : ℝ}

structure IntegerSource where
  scale : ℕ
  interval : ℕ
  reserve : ℕ
  degree : ℕ
  rate : ℕ
  valid : Guarded.Scales scale interval reserve degree

def IntegerSource.generate (s : IntegerSource) (a b c : ℕ) : Option (Offer a b c) :=
  let bound := s.rate*(a*c)
  (s.valid.search a c b bound bound).1.map fun p => ⟨_,p.val.plan,p.property.1⟩

def IntegerSource.plans (s : IntegerSource) : Plans :=
  fun a b c _ => (s.generate a b c).map Offer.middle

noncomputable def IntegerSource.fee (s : IntegerSource) (a b c : ℕ) :=
  let bound := s.rate*(a*c)
  s.valid.bill a c b bound bound

def Graded.parameters (s : Graded) : IntegerSource :=
  ⟨s.origin.n,s.origin.t,s.origin.L,s.degree,s.rate,s.origin.scales⟩

theorem Graded.plans_eq (s : Graded) : s.parameters.plans = s.plans := rfl

theorem Graded.fee_eq (s : Graded) : s.parameters.fee = s.fee := by
  obtain ⟨M,rate,F,guard,⟨n,t,L,c,h⟩⟩ := s
  subst M
  rfl

theorem generated_clock (ha : 0 < A) (hb : 0 < B) (sum : A+B=2)
    (hx : 0 ≤ X) :
    ∃ (t : ℕ) (R K : ℝ) (C : ℕ), 0 < t ∧ ∀ ε : ℝ, 0 < ε → ε ≤ A*B/2 →
    ∃ (src : IntegerSource) (D w : ℕ), ∀ᶠ N : ℕ in atTop, ∀ e : ℕ, 0 < e → (e:ℝ) ≤ (N:ℝ)^(A*B/2-ε) →
    let d := ⌈(N:ℝ)^A⌉₊
    let f := ⌈(N:ℝ)^B⌉₊
    let h := measured N f
    ∀ (p r : ℕ) (hp : 2 ≤ p), 0 < r → ((p^r:ℕ):ℝ) ≤ (N:ℝ)^X →
      let gen := src.plans.backend
      ∃ L : ℕ, Space N (windowRatio B) C h d f L w ∧
        (L:ℝ) ≤ K*(2:ℝ)^(R*penalty (ε/4))*((d:ℝ)*f*logb 2 ((p^r:ℕ):ℝ)/logb 2 N) ∧
        PolynomialRun gen.issue hp r (2^(w*h)) h C D t d e f 1 L ∧
          ∃ u, build gen.issue (Monic.digits_valid hp r) (2^(w*h)) h C D t d e f = some u ∧
            ∃ v, gen u.a u.b u.c (D*(u.a*u.c)) = some v ∧ Tape.read v.tape = some u.body ∧
            let fee := src.fee u.a u.b u.c
            (v.charge fee fee)^2 ≤ 4^t*(d*f) ∧
            v.charge fee fee + u.time h t r (r*width p) d e f +
              Monic.prepare r ≤ L := by
  obtain ⟨t,R,K,C,ht,serve⟩ := graded_clock ha hb sum hx
  refine ⟨t,R,K,C,ht,?_⟩
  intro ε he small
  obtain ⟨s,D,w,all⟩ := serve ε he small
  refine ⟨s.parameters,D,w,?_⟩
  rw [s.plans_eq,s.fee_eq]
  exact all

end ThinMatmul.WordRAM
