import RawAPI

/-! Explicit input schedules and index maps for vector network construction.
A list primitive or a pointer to a stored scalar costs one operation.
The tables below account for enumeration as well as looking up a row. -/
set_option autoImplicit false
set_option cleanup.letToHave false
set_option maxHeartbeats 250000
namespace ThinMatmul.RawPort.Vector
open Transpose GroupedRect
variable {I J U V O : Type} {t s k r d : ℕ}

structure Read (f : I → J) (limit : ℕ) where
  run : I → J × ℕ
  ok : ∀ i, (run i).1 = f i
  fee : ∀ i, (run i).2 ≤ limit

def Read.widen {f : I → J} (p : Read f t) (h : t ≤ s) : Read f s :=
  ⟨p.run,p.ok,fun i => (p.fee i).trans h⟩

def Read.thenDo {f : I → J} {g : J → U} (p : Read f t) (q : Read g s) :
    Read (g ∘ f) (t+s+4) where
  run i := let x := p.run i; let y := q.run x.1; (y.1,x.2+y.2+4)
  ok i := by simp only [p.ok,q.ok,Function.comp_apply]
  fee i := Nat.add_le_add_right (Nat.add_le_add (p.fee i) (q.fee _)) _

def Read.swap (I J : Type) : Read (Prod.swap (α:=I) (β:=J)) 4 :=
  ⟨fun z => ((z.2,z.1),4), fun _ => rfl,fun _ => le_rfl⟩

structure Written (l : Schedule I) (limit : ℕ) where
  out : List I
  cost : ℕ
  ok : out = l.entries
  paid : cost ≤ (l.size+1)*limit
  pos : 0 < l.size

namespace Written
variable {l : Schedule I} {m : Schedule J}

def widen (p : Written l t) (h : t ≤ s) : Written l s :=
  ⟨p.out,p.cost,p.ok,p.paid.trans (Nat.mul_le_mul_left _ h),p.pos⟩

def ord (n : ℕ) (pos : 0 < n) : Written (Schedule.fin n) 8 :=
  ⟨List.finRange n,(n+1)*8,rfl,by rw [Schedule.size_fin],by rwa [Schedule.size_fin]⟩

def product (p : Written l t) (q : Written m s) : Written (l.pair m) (t+s+32) where
  out := p.out.flatMap fun i => q.out.map fun j => (i,j)
  cost := p.cost + q.cost + (p.out.length+1)*((q.out.length+1)*8)
  ok := by rw [p.ok,q.ok];rfl
  paid := by
    have a := p.pos
    have b := q.pos
    have u := Nat.le_mul_of_pos_right l.size b
    have v := Nat.le_mul_of_pos_left m.size a
    rw [Schedule.size_pair,p.ok,q.ok]
    refine le_trans (Nat.add_le_add (Nat.add_le_add p.paid q.paid) le_rfl) ?_
    rw [mul_add,mul_add (l.size*m.size+1) t]
    refine Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ u))
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ v))) ?_
    change (l.size+1)*((m.size+1)*8) ≤ _
    nlinarith only [u,v]
  pos := by rw [Schedule.size_pair];exact Nat.mul_pos p.pos q.pos

def send (p : Written l t) (e : Renaming I U) (f : Read e.to s) :
    Written (e.schedule l) (t+s+8) where
  out := p.out.map fun i => (f.run i).1
  cost := p.cost + (p.out.map (fun i => (f.run i).2)).sum + (p.out.length+1)*8
  ok := by simp only [p.ok,f.ok];rfl
  paid := by
    have h := Cascade.Compile.sum_bounded p.out (fun i => (f.run i).2) (fun i _ => f.fee i)
    have eq : (e.schedule l).size = p.out.length := by
      simp only [p.ok,Renaming.schedule,Schedule.size,List.length_map]
    rw [eq,mul_add,mul_add _ t]
    apply Nat.add_le_add _ le_rfl
    apply Nat.add_le_add
    · rw [p.ok]; exact p.paid
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  pos := by simp only [Renaming.schedule,Schedule.size,List.length_map];exact p.pos

def three (i x y : ℕ) (hi : 0 < i) (hx : 0 < x) (hy : 0 < y) :
    Written (Combine.blocks i x y) 88 :=
  (ord i hi).product ((ord x hx).product (ord y hy))

end Written

end ThinMatmul.RawPort.Vector
