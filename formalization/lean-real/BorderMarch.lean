import BorderPitch

/-! The ideal comparison process for a root. At time t the three
scores include the initial log lengths. Two bits of slack per elapsed
group certify that each actual dot will fund the next group. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
namespace ThinMatmul.Border
open Real Grid
open scoped Classical
variable {I : Type} {B t : ℕ} {v u z V W : Box} {x : Gains}

def Within (t : ℕ) (V : Box) (x : Gains) :=
  ∀ i, 0 < V i ∧ |logb 2 (V i)-x i| ≤ 2*t

def Requires (W : Box) (t : ℕ) (x : Gains) :=
  ∀ i, (W i:ℝ) ≤ (2:ℝ)^(x i-2*t)

def logs (V : Box) : Gains := fun i => logb 2 (V i)

theorem Within.first (h : ∀ i, 0 < V i) : Within 0 V (logs V) := by
  intro i
  simp [h,logs]

theorem Within.used (h : Within t V x) (ok : Requires W t x) : ∀ i, W i ≤ V i := by
  intro i
  have p : (0:ℝ) < V i := by exact_mod_cast (h i).1
  exact Nat.cast_le.mp ((ok i).trans ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show x i-2*t ≤ logb 2 (V i) by linarith [(abs_le.mp (h i).2).1])).trans_eq
    (rpow_logb (by norm_num) (by norm_num) p)))

theorem Within.step {s : ℕ} {S : Series s} {b : List Bool} {H : Box}
    (h : Within t V x) (ok : Requires (fun i => H i^2) t x) (a : S.Axes H b) :
    Within (t+1) (S.coarse V H b) (x+S.score b) := by
  have fund := h.used ok
  intro i
  refine ⟨a.pos_out fund i,?_⟩
  rw [Pi.add_apply,Nat.cast_add,Nat.cast_one]
  have e := abs_le.mp (a.increment fund i)
  have f := abs_le.mp (h i).2
  exact abs_le.mpr ⟨by linarith only [e.1,f.1],by linarith only [e.2,f.2]⟩

inductive March : Box → Box → Type
  | done {v : Box} : March v v
  | push {v u z : Box} (p : Pitch v u) (tail : March u z) : March v z

namespace March

def length {v z : Box} : March v z → ℕ
  | .done => 0
  | .push _ l => l.length+1

def peak {v z : Box} : March v z → ℕ
  | .done => 0
  | .push p l => max (expense p.H) l.peak

def ideal {v z : Box} (l : March v z) (W : Box) (t : ℕ) : Test :=
  match l with
  | .done => fun _ a => if Requires W t a then 1 else 0
  | .push p l => fun j a =>
    if Requires (fun i => p.H i^2) t a then
      totalWeight ((p.S j).selected (p.keep j)) (fun b =>
        (p.S j).prob b * l.ideal W (t+1) ((p.S j).output b) (a+(p.S j).score b))
    else 0

def take (W V : Box) := decide (∀ i, W i ≤ V i)

def back {v z : Box} (l : March v z) (B : ℕ) (W : Box) {I : Type} (U : Stack I) (o : I → Fin 3) : I → ℝ :=
  match l with
  | .done => fun i => if take W (U.dots i) then 1 else 0
  | .push p l => (p.packet U o B).back (l.back B W (p.result U o B) Prod.fst)

def Fits {v z : Box} (l : March v z) (B : ℕ) {I : Type} (U : Stack I) (o : I → Fin 3) : Prop :=
  match l with
  | .done => True
  | .push p l => p.Fits U o B ∧ l.Fits B (p.result U o B) Prod.fst

theorem bounds (l : March v z) (B : ℕ) (W : Box) (U : Stack I) (o : I → Fin 3)
    (i : I) : 0 ≤ l.back B W U o i ∧ l.back B W U o i ≤ 1 := by
  induction l generalizing I with
  | done => simp only [back];split <;> norm_num
  | push p l ih =>
    let V := p.result U o B
    rw [back]
    exact ⟨totalWeight.nonnegative _ (fun b _ => mul_nonneg ((p.S (o i)).positive_probability b)
      (ih V Prod.fst ((p.packet U o B).key (i,b))).1),
      Group.bounded _ (fun j => (ih V Prod.fst j).2) i⟩

theorem dominated (l : March v z) (U : Stack I) (o : I → Fin 3)
    (fits : l.Fits B U o) (W : Box) (i : I) (hi : i ∈ U.keys)
    (fund : Within t (U.dots i) x) :
    l.ideal W t (o i) x ≤ l.back B W U o i := by
  induction l generalizing I x t with
  | done =>
    simp only [back,ideal]
    split
    · next e => simp [take,fund.used e]
    split <;> norm_num
  | push p l ih =>
    simp only [ideal]
    split
    · next e =>
      obtain ⟨cap,fit⟩ := fits
      have ok : Series.Funded p.H (U.dots i) := fund.used e
      have edges : (p.packet U o B).paths i = (p.S (o i)).selected (p.keep (o i)) := by
        simp [Group.paths,Pitch.packet,ok]
      rw [back,Group.back,edges]
      refine totalWeight.mono _ ?_
      intro b hb
      refine mul_le_mul_of_nonneg_left ?_ ((p.S (o i)).positive_probability b)
      let j := (p.packet U o B).key (i,b)
      have reach : j ∈ (p.result U o B).keys :=
        ((p.packet U o B).hit U lengths _).mpr
          ⟨(i,b),((p.packet U o B).edge U i b).mpr ⟨hi,edges.symm ▸ hb⟩,rfl⟩
      have next : Within (t+1) ((p.result U o B).dots j) (x+(p.S (o i)).score b) := by
        change Within _ (lengths ((p.packet U o B).key (i,b))) _
        rw [cap.key i hi b ok hb]
        exact fund.step e (p.secure _ b hb)
      exact ih _ Prod.fst fit j reach next
    exact ((March.push p l).bounds B W U o i).1
end March
end ThinMatmul.Border
