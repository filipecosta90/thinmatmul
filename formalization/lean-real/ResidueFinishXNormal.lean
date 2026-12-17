import ResidueSelectScan

/-! A common height allowance for the eight initial packets and the
last normalization wire. The extra wire has one main edge and no
other terms, including when zero axes are active. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5800
namespace ThinMatmul.IntegralAlgebra.Modular.Expr.Select
open Initial
open SmoothOrders (needed lengthAt Reserved)
attribute [local instance] Lean.Grind.Semiring.natCast
variable {M h t P : ℕ} {hm : 0 < M} {S A B : Type}

theorem Named.raise {x : S × Expr M} {y : S × E M} (v : Named hm h x y)
    (le : h ≤ t) : Named hm t x y := by
  have cap : axisSize M h ≤ axisSize M t := by unfold axisSize; gcongr
  exact ⟨v.1,v.2.1.trans (Nat.succ_le_succ cap),v.2.2.1,fun i =>
    (v.2.2.2 i).trans (Nat.pow_le_pow_right (by decide) (by gcongr))⟩

private theorem liftPairs {xs : List A} {ys : List B} {p q : A → B → Prop}
    (a : List.Forall₂ p xs ys) (f : ∀ x y, p x y → q x y) : List.Forall₂ q xs ys := by
  induction a with
  | nil => exact .nil
  | cons e _ ih => exact .cons (f _ _ e) ih

theorem Emits.raise {fs : Moves M S} {gs : StepList hm S P} (a : Emits hm h fs gs)
    (le : h ≤ t) : Emits hm t fs gs :=
  liftPairs a fun _ _ v i => liftPairs (v i) fun _ _ p => p.raise le

theorem Emits.join {fs xs : Moves M S} {gs ys : StepList hm S P} (a : Emits hm h fs gs)
    (b : Emits hm h xs ys) : Emits hm h (fs++xs) (gs++ys) := by
  unfold Emits IntegralLayers.cleared
  rw [List.map_append]
  exact joinLocal a b
where
  joinLocal {A B : Type} {p : A → B → Prop} {x y : List A} {z u : List B}
      (a : List.Forall₂ p x z) (b : List.Forall₂ p y u) : List.Forall₂ p (x++y) (z++u) := by
    induction a with
    | nil => exact b
    | cons e _ ih => exact .cons e ih

def ratio (M w : ℕ) : ℕ → Expr M
  | 0 => .int 1
  | t+1 => .mul (ratio M w t) (.int (M/w:ℕ))

theorem ratio_size (M w t : ℕ) : (ratio M w t).size ≤ 1 + t*(M+2) := by
  induction t with
  | zero => simp [ratio,size]
  | succ t ih =>
    rw [ratio,size,size,Int.natAbs_natCast,Nat.succ_mul]
    have := (Nat.log2_le_self _).trans (Nat.div_le_self M w)
    omega

theorem ratio_value (hm : 0 < M) (w t : ℕ) :
    (ratio M w t).eval hm = (extension hm).h.map (((M/w:ℕ):E M)^t) := by
  induction t with
  | zero =>
    rw [ratio,eval,Lean.Grind.Semiring.pow_zero,(tower M).D.embed_one]
  | succ t ih =>
    rw [ratio,eval,ih,scalar_nat,Lean.Grind.Semiring.pow_succ,(extension hm).h.mul,
      IntegralLayers.FourierPower.cast]
    rfl

def normal (M w t : ℕ) (i : S) : Wires M S := [(i,ratio M w t)]

theorem normal_ok (hm : 0 < M) (h w t : ℕ) (l : Axes hm) :
    Emits hm (h+t) [normal M w t]
      [PackedFourier.X.factor (P:=P) h l (inverse hm (w:=w)) t] := by
  refine .cons (fun i => .cons ?_ .nil) .nil
  refine ⟨rfl,?_,?_,?_⟩
  · change (ratio M w t).size ≤ _
    have le : t*(M+2) ≤ (h+t)*(M+2) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    unfold axisSize
    have := ratio_size M w t
    omega
  · change (ratio M w t).eval hm = (extension hm).h.map
      (PackedFourier.X.power (inverse hm (w:=w)) t).cleared
    rw [normal_eq,ratio_value]
  · exact fun j => ((Initial.normal h l hm w t (Nat.lt_two_pow_self (n:=M)).le
      (P:=P) i _ List.mem_cons_self) j).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

variable {n H p : ℕ} {gs : SingleRun.Lists} {W : needed n gs → ℕ}
  (R : Reserved n H (lengthAt n gs) p M W)

def complete (t : ℕ) :=
  packet R t ++ [normal M (rootTransform R).n t]

theorem complete_emits (t : ℕ) :
    Emits R.1 (radius n+t) (complete R t) (Replay.one R t).fs :=
  ((packet_emits R t).raise (Nat.le_add_right _ t)).join
    (normal_ok R.1 _ _ t _)

theorem complete_length (t : ℕ) :
    (complete R t).length = 3 + 6*(t*(roots R).length) := by
  erw [complete,List.length_append,packet,program_length]
  change 2+6*(rows R t).length+1 = _
  rw [rows_size]
  omega

end ThinMatmul.IntegralAlgebra.Modular.Expr.Select
