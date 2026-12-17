import RamPortBody

/-! Wire the projected networks. The charge counts actual register
selections and reads on already available scalar and port tables.
Arithmetic producing the scalar entries or the queried matrix
indices themselves is outside this register charge. -/
namespace ThinMatmul.WordRAM.Flat.Registers
open Transpose GroupedRect BatchBuilder
variable {I J O R A : Type} {a t q s n b : ℕ}

structure Wired (P : Network ℤ I O) (t : ℕ) where
  data : Body P t
  src : I → P.Reg × ℕ
  dst : O → P.Reg × ℕ
  src_ok : ∀ i, (src i).1 = P.input i
  dst_ok : ∀ i, (dst i).1 = P.output i
  src_fee : ∀ i, (src i).2 ≤ t
  dst_fee : ∀ i, (dst i).2 ≤ t

namespace Wired
variable {P : Network ℤ I O}

def widen (p : Wired P t) (h : t ≤ s) : Wired P s :=
  ⟨p.data.widen h,p.src,p.dst,p.src_ok,p.dst_ok,fun i => (p.src_fee i).trans h,
    fun i => (p.dst_fee i).trans h⟩

def adjoint (p : Wired P t) : Wired P.transpose (t+16) where
  data := {
    list := p.data.list.reverse.map Gate.transpose
    exact := by rw [p.data.exact];rfl
    cost := p.data.cost+16*(p.data.list.length+1)
    bound := by
      simp only [Network.transpose,List.length_map,List.length_reverse,p.data.exact]
      rw [add_mul]
      exact Nat.add_le_add p.data.bound le_rfl }
  src := p.dst
  dst := p.src
  src_ok := p.dst_ok
  dst_ok := p.src_ok
  src_fee i := (p.dst_fee i).trans (Nat.le_add_right ..)
  dst_fee i := (p.src_fee i).trans (Nat.le_add_right ..)

def slab {B : Cells I R a} (p : Table B t) (y : Schedule O) (nd : y.entries.Nodup)
    (f : O → R) (i : O → Fin a) :
    Wired (Bank.ports B.N y nd (fun j => B.row (f j) (i j))) t where
  data := ⟨p.data.list,p.data.exact,p.data.cost,p.data.bound⟩
  src j := (p.live.origin j,t)
  dst j := p.live.read (f j) (i j)
  src_ok := p.live.io
  dst_ok _ := p.live.ok _ _
  src_fee _ := le_rfl
  dst_fee _ := p.live.fee _ _

end Wired

/-- Keep the projections of all weighted terminal selectors. -/
structure Selectors (P : Network ℤ I O) (f : Fin s → Fin a → O) (out : Fin s → O) (t : ℕ) where
  data : Body P t
  src : I → P.Reg × ℕ
  row : Fin s → Fin a → P.Reg × ℕ
  dst : Fin s → P.Reg × ℕ
  src_ok : ∀ i, (src i).1 = P.input i
  src_fee : ∀ i, (src i).2 ≤ t
  row_ok : ∀ j i, (row j i).1 = P.output (f j i)
  row_fee : ∀ j i, (row j i).2 ≤ t
  dst_ok : ∀ j, (dst j).1 = P.output (out j)
  dst_fee : ∀ j, (dst j).2 ≤ t

namespace Selectors
variable {P : Network ℤ I O} {f : Fin s → Fin a → O} {out : Fin s → O}
  (W : Fin s → Fin a → ℤ)

def hop (p : Selectors P f out t) (i : Fin s) :
    Selectors (Bank.graft P (linear W i) (f i)) (fun j => Sum.inl ∘ f j)
      (fun j => if j = i then .inr () else .inl (out j)) (t+(52*s+128)) where
  data := (p.data.attach (linear W i) (f i) (p.row i) (p.row_ok i) (p.row_fee i)).widen (by omega)
  src k := (.inl (p.src k).1,(p.src k).2+8)
  row j k := (.inl (p.row j k).1,(p.row j k).2+8)
  dst j :=
    let u := (Freeze.Test.encoded (Physical.Port.fin s)).compare j i
    if u.1 then (.inr (.inr (.inl ())),u.2+16)
    else (.inl (p.dst j).1,u.2+(p.dst j).2+16)
  src_ok k := congrArg Sum.inl (p.src_ok k)
  src_fee k := by have := p.src_fee k; dsimp only; omega
  row_ok j k := congrArg Sum.inl (p.row_ok j k)
  row_fee j k := by have := p.row_fee j k;dsimp only;omega
  dst_ok j := by
    have e := (Freeze.Test.encoded (Physical.Port.fin s)).correct j i
    by_cases h : j=i
    · rw [ite_eq_left (e.mpr h),ite_eq_left h]
      rfl
    · rw [ite_eq_right (mt e.mp h),ite_eq_right h]
      exact congrArg Sum.inl (p.dst_ok j)
  dst_fee j := by
    have h := Freeze.Test.encoded_fits (Physical.Port.fin s) [i] j i List.mem_cons_self
    have v : ((Freeze.Test.encoded (Physical.Port.fin s)).compare j i).2 ≤ 52*s+72 :=
      h.trans_eq (Label.ord_fee s)
    have := p.dst_fee j
    dsimp only
    split <;> dsimp only <;> omega

def finish (p : Selectors P f out t) :
    Wired (Bank.ports P (Schedule.fin s) (List.nodup_finRange _) out) t :=
  ⟨⟨p.data.list,p.data.exact,p.data.cost,p.data.bound⟩,p.src,p.dst,p.src_ok,p.dst_ok,p.src_fee,p.dst_fee⟩

def emit : (l : List (Fin s)) → {O : Type} → {P : Network ℤ I O} →
    {f : Fin s → Fin a → O} → {out : Fin s → O} → {t : ℕ} →
    Selectors P f out t → Wired (stack W l P f out) (t+l.length*(52*s+128))
  | [],_,_,_,_,_,p => p.finish.widen (by simp)
  | i::l,_,_,_,_,_,p =>
    (emit l (p.hop W i)).widen (by rw [List.length_cons,Nat.succ_mul l.length];omega)

def beginAt {B : Cells I R a} (p : Table B t) (j : Fin s → R) :
    Selectors B.N (fun i => B.row (j i)) (fun _ => B.zero) t where
  data := p.data
  src k := (p.live.origin k,t)
  row i := p.live.read (j i)
  dst _ := (p.live.zero,t)
  src_ok := p.live.io
  src_fee _ := le_rfl
  row_ok _ _ := p.live.ok _ _
  row_fee _ _ := p.live.fee _ _
  dst_ok _ := p.live.blank
  dst_fee _ := le_rfl

end Selectors
end ThinMatmul.WordRAM.Flat.Registers
