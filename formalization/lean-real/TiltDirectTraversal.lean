import TiltDirectVectors

/-! Charge every traversal of the intermediate coefficient lists. A
shorter tensor stage injects into its successor because its input axis
is nonempty. This controls the intermediate lists even in the transpose. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6300
set_option cleanup.letToHave false
namespace ThinMatmul.BudgetTransfer.Flat.Direct
open Lean.Grind Transpose GroupedRect
open BoundedBank (Allowed)
open Cascade.Compile
variable {m P L s : ℕ} {T : Type}

def scanCeil (P : ℕ) := (P*(P+1)+P+1)*20

def cap (P : ℕ) :=
  ((scanCeil P + scanCeil P + scanCeil P)+(P+1)*8) +
    ((2+P*stageCost P)+(2+P*stageCost P)+(2+P*stageCost P)) +
    (P+1)*((P+1)*12) + 16*(P+P+P+P+P+P+4)^2

theorem cap_poly {f : ℕ → ℕ} (h : Poly f) : Poly (fun i => cap (f i)) := by
  let c := Poly.constant
  let r := h.add (c 1)
  let load := ((((h.mul r).add h).add (c 1)).mul (c 20))
  let stage := (c 2).add (h.mul (stage_poly h))
  let base := (((((h.add h).add h).add h).add h).add h).add (c 4)
  exact (((((load.add load).add load).add (r.mul (c 8))).add
    ((stage.add stage).add stage)).add (r.mul (r.mul (c 12)))).add ((c 16).mul (base.power 2))

theorem scan_le (a : Code m s L) (b : List (Coeff m))
    (steps : a.length ≤ P) (small : s ≤ P) (rows : b.length ≤ P) :
    scan (m:=m) a b ≤ scanCeil P := by unfold scan scanCeil;gcongr

theorem stage_le {a b t : ℕ} (xs : List T) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (sa : a ≤ P) (st : t ≤ P) (sb : b^t ≤ P)
    (last : (write a b xs t).1.length ≤ P) :
    xs.length ≤ P ∧ (write a b xs t).2 ≤ 2+P*stageCost P := by
  rw [write_eq] at last
  exact ⟨rows_le xs ha ht last,(write_le xs ha hb sa st sb last).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ st) _)⟩

end ThinMatmul.BudgetTransfer.Flat.Direct

namespace ThinMatmul.BudgetTransfer.Flat.Data
open ShortListScale IntegralPlain Direct
variable {I x y k m n q t d C M u v P : ℕ} (a : Data I x y k m)

theorem traversal_le
    (s : Fits I x y k) (h : a.WideValid n d C M) (ht : 0 < t) (uv : 0 < u*v)
    (ready : ReadyDirect a u v t P)
    (xf : a.first.length ≤ P) (yf : a.right.length ≤ P) (zf : a.output.length ≤ P)
    (size : (a.vectors t u v).size ≤ P) :
    (a.vectors t u v).traversal ≤ Direct.cap (P^3) := by
  let l := Direct.layers (m:=m) a.first
  let r := Direct.layers (m:=m) a.right
  let o := Direct.layers (m:=m) a.output
  let f := Direct.write (I*(x*y)) a.s l t
  let g := Direct.write (I*(y*k)) a.r r t
  let j := Direct.write a.r (I*(x*k)) o.reverse t
  change (Direct.copies (u*v) f.1).length + g.1.length + j.1.length ≤ P at size
  rw [count_copies] at size
  have inX : f.1.length ≤ P :=
    (Nat.le_mul_of_pos_left _ uv).trans (by omega)
  have hi := (Nat.le_self_pow ht.ne' _).trans ready.ii
  have hx := (Nat.le_self_pow ht.ne' _).trans ready.xx
  have hy := (Nat.le_self_pow ht.ne' _).trans ready.yy
  have hk := (Nat.le_self_pow ht.ne' _).trans ready.kk
  have hs := (Nat.le_self_pow ht.ne' _).trans ready.slots
  have hr := (Nat.le_self_pow ht.ne' _).trans ready.rank
  have sm : P ≤ P^3 := Nat.le_self_pow (by decide) _
  have xp := s.nonempty.trans_le (le_min_iff.mp s.fits).1
  have yp := s.nonempty.trans_le (le_min_iff.mp s.fits).2
  obtain ⟨rp,jp,_⟩ := a.wide_positive h s
  have sp := jp.trans_le a.orig_le_slots
  have small : t ≤ P^3 := (show t ≤ P by have := ready.time;omega).trans sm
  have tu : u*v ≤ P^3 := by
    have pp : 0 < P := s.copies.trans_le hi
    exact (Nat.mul_le_mul ready.uu ready.vv).trans
      ((sq P).symm.le.trans (Nat.pow_le_pow_right pp (by decide)))
  have three {a b c : ℕ} (x : a ≤ P) (y : b ≤ P) (z : c ≤ P) :
      a*(b*c) ≤ P^3 := (Nat.mul_le_mul x (Nat.mul_le_mul y z)).trans_eq (by ring)
  obtain ⟨b₁,s₁⟩ := stage_le l (Nat.mul_pos s.copies (Nat.mul_pos xp yp)) sp ht
    (three hi hx hy) small (ready.slots.trans sm) (inX.trans sm)
  obtain ⟨b₂,s₂⟩ := stage_le r (Nat.mul_pos s.copies (Nat.mul_pos yp s.nonempty)) rp ht
    (three hi hy hk) small (ready.rank.trans sm) (show g.1.length ≤ P^3 by omega)
  have power : (I*(x*k))^t ≤ P^3 := by
    rw [Nat.mul_pow,Nat.mul_pow]
    exact three ready.ii ready.xx ready.kk
  obtain ⟨b₃,s₃⟩ := stage_le o.reverse rp (Nat.mul_pos s.copies (Nat.mul_pos xp s.nonempty))
    ht (hr.trans sm) small power (show j.1.length ≤ P^3 by omega)
  rw [List.length_reverse] at b₃
  have z₁ := scan_le (m:=m) a.first l (xf.trans sm) (hs.trans sm) b₁
  have z₂ := scan_le (m:=m) a.right r (yf.trans sm) (ready.right.trans sm) b₂
  have z₃ := scan_le (m:=m) a.output o (zf.trans sm) (ready.decode.trans sm) b₃
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add z₁ z₂) z₃) (Nat.mul_le_mul_right _ (Nat.succ_le_succ b₃)))
    (Nat.add_le_add (Nat.add_le_add s₁ s₂) s₃)) (copy_le tu (inX.trans sm))) ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by have := ready.uu;have := ready.vv;omega) _)

end ThinMatmul.BudgetTransfer.Flat.Data
