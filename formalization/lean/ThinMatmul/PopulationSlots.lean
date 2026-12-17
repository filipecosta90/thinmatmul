import ThinMatmul.PopulationWords
import ThinMatmul.BatchCanonical

/-!
Counting the coordinates available on either reader in one batch.
The weighted type class fits in the full product, even when the
chosen code does not fill the type class. This is an integer estimate
and needs no assumption on a logarithm.
-/
namespace ThinMatmul.Population
open Interpolate BatchCanonical
variable {a b c p r s d m n I V : Nat} {w : Labels s}

theorem perm_prod {v w : List Nat} (e : v.Perm w) : v.prod = w.prod := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.prod_cons,ih]
  | swap => simp only [List.prod_cons]; grind
  | trans _ _ ih jh => exact ih.trans jh

theorem arrangement_volume (f : Fin 4 → Nat) {l : Letters} (hl : l.length = s) :
    (arrangements s l).length * (l.map f).prod ≤ (f 0 + f 1 + f 2 + f 3)^s := by
  induction s generalizing l with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero hl]
    exact Nat.le_refl _
  | succ s ih =>
    let part := fun a => if a ∈ l then (arrangements s (l.erase a)).map (a :: ·) else []
    have h (a : Fin 4) : (part a).length * (l.map f).prod ≤
        (f 0 + f 1 + f 2 + f 3)^s * f a := by
      by_cases ha : a ∈ l
      · have he : (l.erase a).length = s := by rw [List.length_erase_of_mem ha,hl,Nat.add_sub_cancel]
        have eq := perm_prod ((List.perm_cons_erase ha).map f)
        rw [List.map_cons,List.prod_cons] at eq
        simp only [part,ite_eq_left ha,List.length_map,eq]
        rw [Nat.mul_comm (f a),← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (ih he)
      · simp [part,ha]
    have e := Nat.add_le_add (h 0) (Nat.add_le_add (h 1) (Nat.add_le_add (h 2) (h 3)))
    change (alphabet.flatMap part).length * _ ≤ _
    simp only [List.length_flatMap,alphabet,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_mul]
    rw [Nat.pow_succ,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega

def weighted (p : Nat) (f : Fin 4 → Nat) (a : Fin 4) :=
  (if a = 0 then p else 1) * f a

theorem weight_prod (p : Nat) (f : Fin 4 → Nat) (l : Letters) :
    (l.map (weighted p f)).prod = p^(l.count 0) * (l.map f).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    by_cases h : i = 0 <;>
      simp [h,ih,weighted,Nat.pow_succ] <;> grind

theorem reader_volume (f : Fin 4 → Nat) {R : Nat}
    (total : p*f 0 + f 1 + f 2 + f 3 = (p+1)*R)
    (room : m^d ≤ (typeWords w).length) :
    m^d * (p^(List.ofFn w).count 0 * (List.ofFn (f ∘ w)).prod) ≤ (p+1)^s * R^s := by
  have h := arrangement_volume (weighted p f) (l := List.ofFn w) List.length_ofFn
  rw [← exact_words w,weight_prod,List.map_ofFn] at h
  simp only [weighted,ite_true,Nat.one_mul,show (1:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide,ite_false,total,Nat.mul_pow] at h
  exact Nat.le_trans (Nat.mul_le_mul_right _ room) h

theorem copies_monotone (d m I : Nat) (hn : 0 < n) : nextCopies I d m n ≤ I := by
  apply Nat.le_trans _ (Nat.mul_div_le I (T d m n * (m+n-1)^d))
  apply Nat.mul_le_mul_right
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : m ≤ m+n-1) d)
    (Nat.le_mul_of_pos_left _ (T_bounds ..).1)

theorem slots_reader (f : Fin 4 → Nat) {R : Nat}
    (total : p*f 0 + f 1 + f 2 + f 3 = (p+1)*R) (hm : 0 < m)
    (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w * (List.ofFn (f ∘ w)).prod ≤ I*V*R^s := by
  let g := T d m n * (m+n-1)^d
  let h := (p+1)^s
  have z : n^d ≤ g := Nat.le_trans (Nat.pow_le_pow_left (by omega : n ≤ m+n-1) d)
    (Nat.le_mul_of_pos_left _ (T_bounds ..).1)
  have x : I/g * n^d ≤ I := Nat.le_trans (Nat.mul_le_mul_left _ z) (Nat.div_mul_le_self ..)
  have y := Nat.div_mul_le_self V h
  let t := (List.ofFn (f ∘ w)).prod
  change (m^d * (I/g)) * (V/h * n^d * p^(List.ofFn w).count 0) * t ≤ _
  rw [show (m^d * (I/g)) * (V/h * n^d * p^(List.ofFn w).count 0) * t =
    I/g * n^d * (V/h) * (m^d * (p^(List.ofFn w).count 0 * t)) by grind]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ x) (reader_volume f total room))
  change I * (V/h) * (h * R^s) ≤ _
  rw [← Nat.mul_assoc,Nat.mul_assoc I]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ y)

theorem slots_source (size : (p+1)*r = b+c+a) (hm : 0 < m)
    (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w *
      (List.ofFn (sourceLength a b c ∘ w)).prod ≤ I*V*(b+r)^s := by
  apply slots_reader _ _ hm room
  simp [sourceLength,Nat.mul_add,size]
  grind

theorem slots_target (size : (p+1)*r = b+c+a) (hm : 0 < m)
    (room : m^d ≤ (typeWords w).length) :
    nextCopies I d m n * nextDot V p d n w *
      (List.ofFn (targetLength a b c ∘ w)).prod ≤ I*V*(b+r+a)^s := by
  apply slots_reader _ _ hm room
  simp [targetLength,Nat.mul_add,size]
  grind

end ThinMatmul.Population
