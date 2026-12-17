import SectionThreeStop

/-! The two triangular maps share one set of saved rows. -/
set_option autoImplicit false
namespace ThinMatmul.SectionThree
open Finset SharedScan
noncomputable section
open scoped Classical
variable {d m n k q : ℕ} {K : Type} [CommRing K] {A B V : Type}

def powerRow (M : Fin n → Fin m → K) (r : Word d n) :=
  tensor (fun _ => M) r

theorem full_stage {M : Fin m → Fin m → K} (fit : d ≤ q*k) (r : Word d m) :
    stage M (boundary d k q) r = powerRow M r := by
  have z : mask M (univ : Finset (Fin d)) = fun _ => M := by funext i; simp [mask]
  rw [last_boundary fit, stage,z]; rfl

abbrev Key (d m : ℕ) := Bool × ℕ × Word d m

def Allowed (k q : ℕ) (e : Key d m) :=
  e.2.1 ≤ q ∧ ((e.1 = false ∧ e.2.1 = 0) ∨ far k e.2.2)

def saved (L U : Fin m → Fin m → K) (d k : ℕ) (e : Key d m) (x : Word d m → K) :=
  if e.1 then sources L d k e.2 (fun v => powerRow U v x) else sources U d k e.2 x

theorem Represents.tag [DecidableEq B] {pool : A → V → K} {S : Finset A} {f : V → K}
    (h : Represents pool S f) {pool' : B → V → K} (g : A → B) (l : B → A)
    (left : Function.LeftInverse l g) (ok : ∀ a, pool' (g a) = pool a) :
    Represents pool' (S.image g) f := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun b => c (l b), fun x => ?_⟩
  rw [sum_image left.injective.injOn,hc]
  exact sum_congr rfl fun a _ => by simp only [left a,ok]

theorem card_join [DecidableEq B] {S : Finset A} {T : A → Finset B} {n : ℕ}
    (h : ∀ a ∈ S, (T a).card ≤ n) : (S.biUnion T).card ≤ S.card*n := by
  apply card_biUnion_le.trans
  simpa using (sum_le_sum h)

def widthBound (d m k q : ℕ) := (q+1)*(2^d*m^(3*k))

theorem triangular_pair (hm : 0 < m) (fit : d ≤ q*k)
    {L U : Fin m → Fin m → K} (lo : ∀ i j, i < j → L i j = 0)
    (up : ∀ i j, j < i → U i j = 0) (w : Word d m) :
    ∃ S : Finset (Key d m), S.card ≤ (widthBound d m k q)^2 ∧
      (∀ e ∈ S, Allowed k q e) ∧
      Represents (saved L U d k) S (fun x => powerRow L w (fun v => powerRow U v x)) := by
  let P := saved L U d k
  let g := fun (a : ℕ × Word d m) => (false,a)
  let T := fun a : ℕ × Word d m =>
    if a.1 = 0 then (keys k q a.2).image g else {(true,a)}
  have lower := stopped (by simp : |(-1:ℝ)| = 1) (backward lo) k q w
  rw [full_stage fit] at lower
  obtain ⟨c,hc⟩ := lower
  let F := fun a (x : Word d m → K) => sources L d k a (fun v => powerRow U v x)
  have h : Represents F (keys k q w) (fun x => powerRow L w (fun v => powerRow U v x)) :=
    ⟨c, fun x => hc _⟩
  refine ⟨(keys k q w).biUnion T,?_,?_,substitute (pool' := saved L U d k) h T ?_⟩
  · rw [sq]
    refine (card_join (n := widthBound d m k q) ?_).trans
      (Nat.mul_le_mul_right _ (key_count hm k q w))
    intro a _
    unfold T
    split
    · exact card_image_le.trans (key_count hm _ _ _)
    · rw [card_singleton]
      unfold widthBound
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · intro e he
    obtain ⟨a,ha,hb⟩ := mem_biUnion.mp he
    simp only [keys,mem_filter,mem_product,mem_range,Nat.lt_succ_iff] at ha
    unfold T at hb
    split at hb
    · obtain ⟨b,hkey,rfl⟩ := mem_image.mp hb
      simp only [keys,mem_filter,mem_product,mem_range,Nat.lt_succ_iff] at hkey
      exact ⟨hkey.1.1,hkey.2.imp (fun h => ⟨rfl,h⟩) id⟩
    · obtain rfl := mem_singleton.mp hb
      exact ⟨ha.1.1, .inr (ha.2.resolve_left (by assumption))⟩
  · rintro ⟨j,v⟩ _
    by_cases e : j = 0
    · subst j
      have upper := stopped (by simp : |(1:ℝ)| = 1) (forward up) k q v
      rw [full_stage fit] at upper
      have a : F (0,v) = powerRow U v := by
        have hb : boundary d k 0 = ∅ := by simp [boundary]
        simp [F,sources,hb,empty_stage]
      rw [a]
      exact upper.tag g Prod.snd (fun _ => rfl) (fun _ => rfl)
    · have a : F (j,v) = P (true,j,v) := rfl
      rw [a]
      exact from_entry (by simp [T,e])
end
end ThinMatmul.SectionThree
