import WindowTab

/-! Generate all three arrays, the initial and terminal placements and all
masks. Read-only queries to the given view include its port functions,
sparse steps, rational scores and the coordinates of their coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat
open SmoothOrders IntegralAlgebra Layer WindowPower GroupedRect.Combine
open Sweep.Trial (Run)
open Aspect.Scale (eraseSteps charges)
variable {A S : Type} {I x y k m M n t : ℕ}

namespace Tabulate

def testFee (s d : ℕ) := s*(s+16) + d*12 + 16

def test [DecidableEq S] (s : Schedule S) (nd : s.entries.Nodup)
    (d : ℕ) (b : Band S ℚ) : Run (capture (enum s nd) d b) (testFee s.size d) := by
  let g := fill (b.grade ∘ (enum s nd).symm) (t:=s.size+4) fun i =>
    let a := fetch s nd i
    ⟨(b.grade a.out.1,a.out.2+3),by simp only [a.ok,Function.comp_apply],by
      dsimp only;have := a.paid;omega⟩
  let w := rows (List.range d) b.charge (t:=4) (fun i => ⟨(b.charge i,4),rfl,le_rfl⟩)
  exact ⟨(⟨b.lo,b.hi,b.τ,b.positive,g.out.1,w.out.1⟩,g.out.2+w.out.2+16),
    by simp only [g.ok,w.ok,capture], by
      have h := w.paid.trans (Nat.mul_le_mul_right _ (List.length_range (n:=d)).le)
      exact Nat.add_le_add_right (Nat.add_le_add g.paid h) _⟩

/-- This accounts for three forward scans (each comparison plus advancing
the cursor), or one inverse and one forward scan. A port query and
destructuring use at most four additional probes. -/
def portFee (M : ℕ) := M*(8*M+16+12)

def ports (f : Fin n → A) (hn : n ≤ M) (p : ℕ) (hp : p ≤ 8*M+16) :
    Run (tab f) (portFee M) :=
  (fill f (t:=8*M+16) fun i => ⟨(f i,p),rfl,hp⟩).widen (Nat.mul_le_mul_right _ hn)

def cost (M : ℕ) :=
  6*portFee M + 3*codeFee M M M M + M*(testFee M M+8) + 32*(M+1)

theorem mono {s d b P : ℕ} (a : s ≤ M) (h : d ≤ M) (e : b ≤ M) (f : P ≤ M) :
    codeFee s d b P ≤ codeFee M M M M := by
  unfold codeFee rowFee lineFee;gcongr
end Tabulate

namespace View
open Tabulate
variable (w : View I x y k m)

structure Small (M : ℕ) : Prop where
  j : w.layout.orig.size ≤ M
  s : w.layout.slots.size ≤ M
  u : w.rightSlots.size ≤ M
  v : w.outputSlots.size ≤ M
  P : w.P ≤ M
  Q : w.Q ≤ M
  B : w.B ≤ M
  X : w.X.length ≤ M
  Y : w.Y.length ≤ M
  Z : w.Z.length ≤ M
  r : w.r ≤ M
  ys : (blocks I y k).size ≤ M
  zs : (blocks I x k).size ≤ M
  tests : w.bands.length ≤ M
  dim : Fourier.rank (orders m) ≤ M

def priced (a : w.Small M) : Run w.extract (Tabulate.cost M) := by
  let i := w.layout.orig.size
  let b := w.layout.slots.size
  let l := w.rightSlots.size
  let r := w.outputSlots.size
  have hi : i ≤ M := a.j
  have hb : b ≤ M := a.s
  have hl : l ≤ M := a.u
  have hr : r ≤ M := a.v
  have hs := a.ys
  have ht := a.zs
  let p := Tabulate.ports (f w ∘ w.layout.place ∘ (e w).symm) hi
    (i+1+(2*b+4)+4) (by omega)
  let q := Tabulate.ports (fun j => (w.layout.atSlot ((f w).symm j)).map (e w)) hb
    (b+1+(2*i+4)+4) (by omega)
  let x1 := Tabulate.code (m:=m) w.layout.slots w.layout.distinct (eraseSteps w.X)
  let y1 := Tabulate.code (m:=m) w.rightSlots w.right_nd (eraseSteps w.Y)
  let z1 := Tabulate.code (m:=m) w.outputSlots w.output_nd (eraseSteps w.Z)
  let ks := Tabulate.ports (w.key ∘ (e w).symm) hi (i+1+4) (by omega)
  let ys := Tabulate.ports (fun j => g w (w.loadY ((blocks I y k).entries.get j))) hs
    ((blocks I y k).size+1+(2*l+4)+4) (by omega)
  let zs := Tabulate.ports (fun j => h w (w.loadZ ((blocks I x k).entries.get j))) ht
    ((blocks I x k).size+1+(2*r+4)+4) (by omega)
  let target := Tabulate.ports (fun j =>
      let a := w.ports j
      (f w a.1,g w a.2.1,h w a.2.2)) a.r
    (2*b+4+(2*l+4)+(2*r+4)+4) (by omega)
  let bs := rows w.bands (capture (f w) (eraseSteps w.X).length)
    (test w.layout.slots w.layout.distinct _)
  let v : Data I x y k m := {
    j := i, s := b, u := l, v := r, r := w.r, P := w.P, Q := w.Q, B := w.B, D := w.D
    exponent := charges w.X + charges w.Y + charges w.Z
    place := p.out.1
    fromSlot := q.out.1
    agreement := by simp only [q.ok,p.ok];exact w.extract.agreement
    first := x1.out.1
    right := y1.out.1
    output := z1.out.1
    keys := ks.out.1
    ys := ys.out.1
    zs := zs.out.1
    target := target.out.1
    tests := bs.out.1 }
  let fee := p.out.2+q.out.2+ks.out.2+ys.out.2+zs.out.2+target.out.2+
    (x1.out.2+y1.out.2+z1.out.2)+bs.out.2+8*(w.X.length+w.Y.length+w.Z.length)+32
  refine ⟨(v,fee),?_,?_⟩
  · simp only [v,p.ok,q.ok,x1.ok,y1.ok,z1.ok,ks.ok,ys.ok,zs.ok,target.ok,bs.ok]
    rfl
  · have h1 := p.paid;have h2 := q.paid;have h3 := ks.paid;have h4 := ys.paid
    have h5 := zs.paid;have h6 := target.paid
    have sx : (eraseSteps w.X).length ≤ M := by simpa [eraseSteps] using a.X
    have sy : (eraseSteps w.Y).length ≤ M := by simpa [eraseSteps] using a.Y
    have sz : (eraseSteps w.Z).length ≤ M := by simpa [eraseSteps] using a.Z
    have xlim := x1.paid.trans (Tabulate.mono a.s a.dim a.P sx)
    have ylim := y1.paid.trans (Tabulate.mono a.u a.dim a.Q sy)
    have zlim := z1.paid.trans (Tabulate.mono a.v a.dim a.B sz)
    have blim := bs.paid.trans (Nat.mul_le_mul a.tests
      (Nat.add_le_add_right (show testFee w.layout.slots.size (eraseSteps w.X).length ≤
        testFee M M by unfold testFee; have := a.s;gcongr) _))
    have := a.X;have := a.Y;have := a.Z
    dsimp only [Tabulate.cost,fee];omega

end View
end ThinMatmul.BudgetTransfer.Flat
