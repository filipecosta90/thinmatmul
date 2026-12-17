import RegSketch

/-! A preprojection generator returns gate operands, input and output
locations, and the number of operations used to compute them. The
coefficient arithmetic and the encoding of names are charged separately. -/
set_option autoImplicit false
namespace ThinMatmul.RawPort
open Transpose GroupedRect
universe w
variable {K : Type w} {I O J T : Type} {t s k : ℕ}

structure RawCode (P : Network K I O) (t : ℕ) where
  gates : List (Gate K P.Reg)
  src : I → P.Reg × ℕ
  dst : O → P.Reg × ℕ
  cost : ℕ
  exact : gates = P.gates
  src_ok : ∀ i, (src i).1 = P.input i
  dst_ok : ∀ j, (dst j).1 = P.output j
  bound : cost ≤ (P.gates.length+1)*t
  src_fee : ∀ i, (src i).2 ≤ t
  dst_fee : ∀ j, (dst j).2 ≤ t

namespace RawCode
variable {P : Network K I O}

def widen (p : RawCode P t) (h : t ≤ s) : RawCode P s :=
  ⟨p.gates,p.src,p.dst,p.cost,p.exact,p.src_ok,p.dst_ok,p.bound.trans (Nat.mul_le_mul_left _ h),
    fun i => (p.src_fee i).trans h,fun j => (p.dst_fee j).trans h⟩

def adjoint (p : RawCode P t) : RawCode P.transpose (t+16) where
  gates := p.gates.reverse.map Gate.transpose
  src := p.dst
  dst := p.src
  cost := p.cost + (p.gates.length+1)*16
  exact := by rw [p.exact];rfl
  src_ok := p.dst_ok
  dst_ok := p.src_ok
  bound := by
    simp only [p.exact,Network.transpose,List.length_map,List.length_reverse]
    rw [Nat.mul_add]
    exact Nat.add_le_add p.bound le_rfl
  src_fee i := (p.dst_fee i).trans (Nat.le_add_right ..)
  dst_fee j := (p.src_fee j).trans (Nat.le_add_right ..)

def ports (p : RawCode P t) (y : Schedule J) (nd : y.entries.Nodup)
    (f : J → O) (read : J → O × ℕ) (hit : ∀ j, (read j).1 = f j)
    (small : ∀ j, (read j).2 ≤ k) : RawCode (Bank.ports P y nd f) (t+k) where
  gates := p.gates
  src := p.src
  dst j := let v := read j; let w := p.dst v.1; (w.1,w.2+v.2)
  cost := p.cost
  exact := p.exact
  src_ok := p.src_ok
  dst_ok j := by dsimp only;rw [hit,p.dst_ok];rfl
  bound := p.bound.trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  src_fee i := (p.src_fee i).trans (Nat.le_add_right ..)
  dst_fee j := Nat.add_le_add (p.dst_fee _) (small j)

def link {Q : Network K O J} (p : RawCode P t) (q : RawCode Q s) :
    RawCode (Link.link P Q) (t+s+64) where
  gates := p.gates.map (Link.move Sum.inl) ++
    Q.inputs.entries.map (Link.bridge (fun j => (p.dst j).1) (fun j => (q.src j).1)) ++
    q.gates.map (Link.move Sum.inr)
  src i := (.inl (p.src i).1,(p.src i).2+8)
  dst j := (.inr (q.dst j).1,(q.dst j).2+8)
  cost := p.cost + q.cost + Q.inputs.size*(t+s) +
    (p.gates.length+Q.inputs.size+q.gates.length+1)*64
  exact := by rw [p.exact,q.exact,funext p.dst_ok,funext q.src_ok];rfl
  src_ok i := congrArg Sum.inl (p.src_ok i)
  dst_ok j := congrArg Sum.inr (q.dst_ok j)
  bound := by
    simp only [p.exact,q.exact,Link.link,List.length_append,List.length_map,Schedule.size]
    rw [Nat.mul_add _ (t+s) 64]
    apply Nat.add_le_add _ le_rfl
    apply (Nat.add_le_add (Nat.add_le_add p.bound q.bound) le_rfl).trans
    nlinarith only [Nat.zero_le (t*Q.gates.length),Nat.zero_le (s*P.gates.length)]
  src_fee i := by dsimp only;have := p.src_fee i;omega
  dst_fee j := by dsimp only;have := q.dst_fee j;omega

def graft {Q : Network K J T} (p : RawCode P t) (q : RawCode Q s)
    (f : J → O) (read : J → O × ℕ) (hit : ∀ j, (read j).1 = f j)
    (small : ∀ j, (read j).2 ≤ k) : RawCode (Bank.graft P Q f) (t+s+k+64) :=
  let x := ((p.ports Q.inputs Q.inDistinct f read hit small).link q).widen
    (s:=t+s+k+64) (by omega)
  { gates := x.gates
    cost := x.cost
    exact := x.exact
    bound := x.bound
    src := x.src
    src_ok := x.src_ok
    src_fee := x.src_fee
    dst := Sum.elim (fun i => (.inl (p.dst i).1,(p.dst i).2+8))
      (fun j => (.inr (q.dst j).1,(q.dst j).2+8))
    dst_ok := by
      intro i;cases i with
      | inl i => exact congrArg Sum.inl (p.dst_ok i)
      | inr j => exact congrArg Sum.inr (q.dst_ok j)
    dst_fee := by
      intro i;cases i with
      | inl i => dsimp only [Sum.elim_inl];have := p.dst_fee i;omega
      | inr j => dsimp only [Sum.elim_inr];have := q.dst_fee j;omega }

end RawCode
end ThinMatmul.RawPort
