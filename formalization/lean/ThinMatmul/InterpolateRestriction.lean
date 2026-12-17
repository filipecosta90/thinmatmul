import ThinMatmul.InterpolateBatch
import ThinMatmul.PanelMatrix

/-!
# A type class of reader words and the one-batch restriction

The type is specified by one prototype word of length s. We use its
entire permutation class, selecting as many distinct words as fit in
the chosen number of base-m digits. For triangular slices the two
readers must select the same word. Evaluation and the square test
then give the same word to the held leg and return d dot coordinates.
-/

namespace ThinMatmul.Interpolate
open Lean.Grind ThinMatmul.Panel ThinMatmul.DisjointRecovery ThinMatmul.PackedDigit
universe u
variable {K : Type u} [CommRing K] {s d m n : Nat}

abbrev Labels (s : Nat) := Word s (Fin 4)
abbrev Digits (d m : Nat) := Word d (Fin m)

def typeWords (w : Labels s) :=
  (indices (Schedule.fin 4) s).filter fun u => decide ((List.ofFn u).Perm (List.ofFn w))

theorem type_words (w : Labels s) :
    (typeWords w).Nodup ∧ (typeWords w).length ≤ 4^s ∧
      ∀ v, v ∈ typeWords w ↔ (List.ofFn v).Perm (List.ofFn w) := by
  refine ⟨(indices_nodup _ (List.nodup_finRange _) s).filter _,?_,?_⟩
  · exact Nat.le_trans (List.length_filter_le ..) (by rw [indices_size,Schedule.size_fin]; exact Nat.le_refl _)
  · intro v
    simp [typeWords,indices_cover]

theorem select_words (w : Labels s) (room : m^d ≤ (typeWords w).length) :
    ∃ code : Digits d m → Labels s, Function.Injective code ∧
      ∀ h, (List.ofFn (code h)).Perm (List.ofFn w) := by
  let D := indices (Schedule.fin m) d
  have cap : D.length ≤ (typeWords w).length := by
    unfold D
    rw [indices_size,Schedule.size_fin]
    exact room
  let address := fun h : Digits d m => D.idxOf h
  have fit : ∀ h, address h < (typeWords w).length := fun h =>
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (indices_cover (Schedule.fin m) h)) cap
  let code := fun h => (typeWords w)[address h]'(fit h)
  refine ⟨code,?_,fun h => ((type_words w).2.2 _).mp (List.getElem_mem _)⟩
  intro i j eq
  have e : address i = address j := (type_words w).1.getElem_inj.mp eq
  have ei := List.idxOf_lt_length_of_mem (indices_cover (Schedule.fin m) i)
  have ej := List.idxOf_lt_length_of_mem (indices_cover (Schedule.fin m) j)
  exact (List.getElem_idxOf ei).symm.trans
    ((show D[address i] = D[address j] by simp [e]).trans (List.getElem_idxOf ej))

def weight (w : Labels s) := ((List.ofFn w).map Fin.val).sum

theorem weight_eq (x y : Labels s) (e : (List.ofFn x).Perm (List.ofFn y)) :
    weight x = weight y := by
  suffices ∀ a b : List Nat, a.Perm b → a.sum = b.sum from this _ _ (e.map Fin.val)
  intro a b h
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap i j l => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem ordered (x y : Labels s) (le : ∀ i, y i ≤ x i) :
    weight y ≤ weight x ∧ (weight x = weight y → x = y) := by
  induction s with
  | zero => exact ⟨by simp [weight],fun _ => by funext i; exact Fin.elim0 i⟩
  | succ s ih =>
    let u := fun i : Fin s => x i.succ
    let v := fun i : Fin s => y i.succ
    obtain ⟨sum,eq⟩ := ih u v (fun i => le i.succ)
    have e (a : Labels (s+1)) :
        weight a = (a 0).val + weight (s := s) (fun i => a i.succ) := by
      rw [weight,List.ofFn_succ,List.map_cons,List.sum_cons]; rfl
    rw [e,e]
    change (y 0).val + weight v ≤ (x 0).val + weight u ∧
      ((x 0).val + weight u = (y 0).val + weight v → _)
    have := le 0
    refine ⟨by omega,?_⟩
    intro h
    rw [funext_iff,Fin.forall_fin_succ]
    exact ⟨by omega,fun i => congrFun (eq (by omega)) i⟩

theorem prod_ne (f : Fin s → K) (hne : prod f ≠ 0) : ∀ i, f i ≠ 0 := by
  induction s with
  | zero => exact fun i => Fin.elim0 i
  | succ s ih =>
    rw [prod,List.ofFn_succ,List.prod_cons] at hne
    rw [Fin.forall_fin_succ]
    refine ⟨fun h => hne (by rw [h,Semiring.zero_mul]),?_⟩
    apply ih (fun i => f i.succ)
    intro e
    unfold prod at e
    exact hne (by rw [e,Semiring.mul_zero])

def Triangular (A : Fin s → Fin 4 → Fin 4 → K) : Prop :=
  ∀ i a b, a < b → A i a b = 0

def block (A : Fin s → Fin 4 → Fin 4 → K) (v w : Labels s) :=
  prod (fun i => A i (v i) (w i))

theorem triangular (A : Fin s → Fin 4 → Fin 4 → K) (lower : Triangular A)
    (v w : Labels s) (same : (List.ofFn v).Perm (List.ofFn w))
    (hne : block A v w ≠ 0) : v = w := by
  have nz := prod_ne _ hne
  apply (ordered v w ?_).2 (weight_eq _ _ same)
  intro i
  have h : ¬ v i < w i := fun h => nz i (lower i _ _ h)
  omega

theorem restriction {K : Type u} [Field K] (q : Fin (m+n-1) → K) (distinct : Function.Injective q)
    (A : Fin s → Fin 4 → Fin 4 → K) (lower : Triangular A)
    (w : Labels s) (code : Digits d m → Labels s) (inj : Function.Injective code)
    (typed : ∀ h, (List.ofFn (code h)).Perm (List.ofFn w))
    (x h k : Digits d m) (y u : Digits d n) :
    total (evaluations d m n) (fun a => held q a x * first q a h y * second q a k u *
      block A (code h) (code k)) =
      if x = h ∧ h = k ∧ y = u then block A (code x) (code x) else 0 := by
  by_cases eq : h = k
  · subst k
    rw [← through_total _ _ (fun z => z * block A (code h) (code h))
      (fun a b => Semiring.right_distrib a b _),diagonal q distinct]
    by_cases e : x = h ∧ y = u
    · simp [e.1,e.2,Semiring.one_mul]
    · simp [e,Semiring.zero_mul]
  · have zero : block A (code h) (code k) = 0 := by
      apply Classical.byContradiction
      intro hne
      exact eq (inj (triangular A lower _ _ ((typed h).trans (typed k).symm) hne))
    simp [zero,eq,Semiring.mul_zero,total_zero]

end ThinMatmul.Interpolate
