import ThinMatmul.ReaderPolicyRoomRemainders

/-!
# Joint rounding loss across roots and windows

For each fixed label tuple, the retained positions are the product
of the local chart images. A product estimate counts the joint loss
inside a window. The same estimate bounds the product of the retained
fractions across successive windows, even with different local sizes.
-/
namespace ThinMatmul.ReaderPolicy
open Lean.Grind BlockVariance BlockVariance.Reader ReaderResidue
universe u
variable {K : Type u} [CommRing K] {N : Nat}
    {l : List (Reader K N)} {a : Reader K N}

structure Retention (N : Nat) where
  initial : Nat
  kept : Nat
  roots : Nat
  pos : 0 < initial
  less : kept ≤ initial
  loss : N^91*(initial-kept) ≤ roots*N^10*initial

namespace Retention
variable (x y : Retention N)

def one (N : Nat) : Retention N := ⟨1,1,0,by decide,by decide,by simp⟩

def product : Retention N where
  initial := x.initial*y.initial
  kept := x.kept*y.kept
  roots := x.roots + y.roots
  pos := Nat.mul_pos x.pos y.pos
  less := Nat.mul_le_mul x.less y.less
  loss := by
    have eq : x.initial*y.initial-x.kept*y.kept =
        (x.initial-x.kept)*y.initial + (y.initial-y.kept)*x.kept := by
      have l := Nat.mul_le_mul_right y.initial x.less
      have r := Nat.mul_le_mul_left x.kept y.less
      rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm y.initial x.kept,Nat.mul_comm y.kept x.kept]
      omega
    rw [eq,Nat.mul_add,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add
    · rw [← Nat.mul_assoc,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ x.loss
    · rw [← Nat.mul_assoc,Nat.mul_comm x.initial y.initial,← Nat.mul_assoc]
      exact Nat.mul_le_mul y.loss x.less

def total : List (Retention N) → Retention N
  | [] => one N
  | x::xs => x.product (total xs)

theorem total_eq (xs : List (Retention N)) :
    (total xs).initial = (xs.map Retention.initial).prod ∧
    (total xs).kept = (xs.map Retention.kept).prod ∧
    (total xs).roots = (xs.map Retention.roots).sum := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    simp only [total,product,List.map_cons,List.prod_cons,List.sum_cons,ih.1,ih.2.1,ih.2.2,true_and]

theorem budget (hn : 2 ≤ N) {d : Nat} (hd : d ≤ N^5) (bound : x.roots ≤ 4*d*N) :
    N^50*(x.initial-x.kept) < x.initial := by
  have h := Nat.mul_le_mul_left (N^50) x.loss
  rw [← Nat.mul_assoc,Nat.mul_comm (N^50),Nat.mul_assoc,← Nat.mul_assoc (N^50)] at h
  apply Nat.lt_of_mul_lt_mul_left (a := N^91)
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right
    (ReaderSwap.global_budget hn d _ hd bound) x.pos)

theorem all_windows (xs : List (Retention N)) (hn : 2 ≤ N) {d : Nat}
    (hd : d ≤ N^5) (bound : (xs.map Retention.roots).sum ≤ 4*d*N) :
    N^50 * ((xs.map Retention.initial).prod - (xs.map Retention.kept).prod) <
      (xs.map Retention.initial).prod := by
  obtain ⟨a,b,c⟩ := total_eq xs
  rw [← a,← b]
  exact (total xs).budget hn hd (by rw [c]; exact bound)

end Retention

/-- Simultaneous chart images, indexed by occurrences of roots. -/
abbrev Charts (q : Word l) := ∀ {a}, (i : Cursor a l) → Snapshot (a.shape (i.label q))

namespace Charts

def tail {q : Word (a::l)} (z : Charts q) : Charts q.2 :=
  fun i => z (.later a i)

def kept : {l : List (Reader K N)} → (q : Word l) → Charts q → Nat
  | [],_,_ => 1
  | _::_,q,z => (z .here).now.schedule.size * kept q.2 (tail z)

def Small (q : Word l) (z : Charts q) :=
  ∀ {a} (i : Cursor a l), 0 < (a.shape (i.label q)).schedule.size ∧
    N^91 * (z i).remainders.length ≤ N^10 * (a.shape (i.label q)).schedule.size

theorem count (q : Word l) (z : Charts q) (ok : Small q z) :
    0 < WindowShear.multiplicity (roots l) q ∧
    kept q z ≤ WindowShear.multiplicity (roots l) q ∧
    N^91*(WindowShear.multiplicity (roots l) q - kept q z) ≤
      l.length*N^10*WindowShear.multiplicity (roots l) q := by
  induction l with
  | nil => exact ⟨(Retention.one N).pos,(Retention.one N).less,(Retention.one N).loss⟩
  | cons a l ih =>
    let p := a.shape q.1
    let w := z .here
    have cost : 0 < p.schedule.size ∧ N^91*w.remainders.length ≤ N^10*p.schedule.size := ok .here
    have eq : w.now.schedule.size + w.remainders.length = p.schedule.size := w.remainder_count
    let x : Retention N := ⟨p.schedule.size,w.now.schedule.size,1,cost.1,by omega,
      by rw [Nat.one_mul,show p.schedule.size-w.now.schedule.size = w.remainders.length by omega]
         exact cost.2⟩
    have h := ih q.2 (tail z) (fun i => ok (.later a i))
    let y : Retention N :=
      ⟨WindowShear.multiplicity (roots l) q.2,kept q.2 (tail z),l.length,h.1,h.2.1,h.2.2⟩
    rw [List.length_cons,Nat.add_comm l.length 1]
    exact ⟨(x.product y).pos,(x.product y).less,(x.product y).loss⟩

def account (q : Word l) (z : Charts q) (ok : Small q z) : Retention N :=
  ⟨WindowShear.multiplicity (roots l) q,kept q z,l.length,
    (count q z ok).1,(count q z ok).2.1,(count q z ok).2.2⟩

end Charts

namespace Setup
variable (s : Setup l) (q : Word l)

def charts : Charts q := fun {a} i => s.snapshot i q a.m

theorem charts_small (hn : 4 ≤ N)
    (entry : ∀ {a} (i : Cursor a l), N^92 ≤ least (a.shape (i.label q)) ∧
      0 < (a.shape (i.label q)).schedule.size ∧ a.m ≤ 4*N^2) :
    Charts.Small q (s.charts q) := by
  intro a i
  obtain ⟨initial,pos,t⟩ := entry i
  exact ⟨pos,s.absolute_loss i q hn initial t⟩

end Setup

end ThinMatmul.ReaderPolicy
