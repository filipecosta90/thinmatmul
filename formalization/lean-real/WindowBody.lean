import WindowPlace
set_option maxHeartbeats 400000
set_option maxRecDepth 3800
namespace ThinMatmul.ChainRows.Explicit
open IntegralAlgebra
open IntegralAlgebra.BodyColumns
open IntegralAlgebra.BodyColumns.Ready (Room valid)
open PackedRestriction (Row Slot Eval Dimensions Wire)
open PackedReserve (Within embed)
open PackedFourier (Table forward backward)
variable {m C b d : ℕ} {hm : 0 < m} {U : Type}
  {P A L R : Dimensions} {ok : U → Prop} {q : Table (K hm) P d}


abbrev Digits (hm : 0 < m) {P : Dimensions} {d : ℕ} (q : Table (K hm) P d) :=
  ∀ a k, k < d → {l : List (Part m) // q.root a k = Fourier.root (l.map (digit hm))}

variable (r : Ready hm C b P d q) (v : Digits hm q) (a : Fin 3) (x : U → Row)

def readOne (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (k : ℕ) (h : k < d) :
    Action hm C b 1 0 ok
      (fun i (j : Fin (P a k)) => forward (q.root a k) (x i k).toNat j) := by
  let l := (v a k h).val
  let p := fun i => (⟨(x i k).toNat % P a k,Nat.mod_lt _ (r.pos a k h)⟩ : Fin (P a k))
  let A := Action.single (b:=b) (r.cap a k h)
    (fun i j => power hm l (j.val*i.val))
    (fun _ _ => (power_bits hm l _).weaken (Nat.two_pow_pos _))
  refine A.adapt p (fun _ _ => trivial) ?_
  intro i hi j
  rw [power_raw,forward,(v a k h).property]
  simp only [p,Nat.mod_eq_of_lt (fits i hi k h),l]

def inverseOne (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (k : ℕ) (h : k < d) :
    Action hm C b 1 1 ok
      (fun i (j : Fin (P a k)) => backward (q.root a k) (q.inv a k) (x i k).toNat j) := by
  let l := (v a k h).val
  let p := fun i => (⟨(x i k).toNat % P a k,Nat.mod_lt _ (r.pos a k h)⟩ : Fin (P a k))
  let A := Action.single (b:=b) (r.cap a k h)
    (fun i j => (BodyColumns.inv hm (P a k)).times (power hm l ((Fourier.J i).val*j.val)))
    (fun _ _ => (inv_bits hm l _ _).weaken r.sized)
  refine A.adapt p (fun _ _ => trivial) ?_
  intro i hi j
  have hp : p i = ⟨(x i k).toNat,fits i hi k h⟩ := Fin.ext (Nat.mod_eq_of_lt (fits i hi k h))
  rw [hp,backward,dite_eq_left (fits i hi k h),Fourier.entry,(v a k h).property,
    r.inv a k h]
  exact congrArg (_ * ·) (power_raw hm l _)

def readCols (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d) :
    Action hm C b w 0 ok (fun i (t : Eval (P a) w) => q.read a (x i) t) := by
  induction w with
  | zero => exact Action.empty hm C b ok
  | succ k ih =>
    exact (ih (by omega)).join (readOne r v a x fits k h)

def inverseCols (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d) :
    Action hm C b w w ok (fun i (t : Eval (P a) w) => q.recover a (x i) t) := by
  induction w with
  | zero => exact Action.empty hm C b ok
  | succ k ih =>
    exact (ih (by omega)).join (inverseOne r v a x fits k h)


theorem readPlace (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d)
    (i : U) : (readCols r v a x fits w h).place i = (r.readCols a x fits w h).place i := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [readCols,Ready.readCols]
    exact Prod.ext (ih (by omega)) rfl

theorem inversePlace (fits : ∀ i, ok i → ∀ j < d, (x i j).toNat < P a j) (w : ℕ) (h : w ≤ d)
    (i : U) : (inverseCols r v a x fits w h).place i = (r.inverseCols a x fits w h).place i := by
  induction w with
  | zero => rfl
  | succ k ih =>
    rw [inverseCols,Ready.inverseCols]
    exact Prod.ext (ih (by omega)) rfl

variable (e : Room A L P d)
def Y : Action hm C b (d+(d+d)) (0+(0+d)) (valid d A L 1) q.atY :=
  ((readCols r v 0 (fun x => x.2.1) (e.second 1) d le_rfl).join
    ((readCols r v 1 Prod.fst (e.first 1) d le_rfl).join
      (inverseCols r v 2 (fun x => x.2.2) (e.third 1) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atY; simp only [id]; grind)

def Z : Action hm C b (d+(d+d)) (d+(0+0)) (valid d A L 2) q.atZ :=
  ((inverseCols r v 0 (fun x => x.2.2) (e.third 2) d le_rfl).join
    ((readCols r v 1 (fun x => x.2.1) (e.second 2) d le_rfl).join
      (readCols r v 2 Prod.fst (e.first 2) d le_rfl))).adapt id
        (fun _ h => h) (by intros; unfold Table.atZ; simp only [id]; grind)



theorem Y_place (z : Slot) : (Y r v e).place z = (r.Y e).place z := by
  simp only [Y,Ready.Y,Action.adapt,Action.join,id,readPlace,inversePlace]

theorem Z_place (z : Slot) : (Z r v e).place z = (r.Z e).place z := by
  simp only [Z,Ready.Z,Action.adapt,Action.join,id,readPlace,inversePlace]

end ThinMatmul.ChainRows.Explicit
