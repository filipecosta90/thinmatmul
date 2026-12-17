import ThinMatmul.BlockVarianceWindow
import ThinMatmul.WindowShearVary

/-!
# Grades read from the labels of the actual split slots

Permutations can reorder the split labels before or after the spare
digit is added. The count of every label event determines the full
multiset, including the unused reserve coordinates.
-/
namespace ThinMatmul.BlockVariance
open Lean.Grind Std GradedMoments
open ThinMatmul.WindowShear (Root Labels slots observe allLabels multiplicity)
attribute [local instance] Semiring.natCast
universe u v
variable {A : Type v} [Field A] [LE A] [LT A] [LawfulOrderLT A] [IsLinearOrder A]
  [OrderedRing A] {K : Type u} [CommRing K] {P h n d k B : Nat}
  {moves : List Move} {I J : Type}

private theorem replicated (l : List I) (p : I → Bool) (c : Nat) :
    (l.flatMap (fun i => List.replicate c i)).countP p = c*l.countP p := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons,List.countP_append,List.countP_replicate,ih,List.countP_cons]
    split <;> simp [Nat.mul_succ,Nat.add_comm]

theorem label_copies (h : Nat) (l : List (Root K P)) (flat : ∀ x, multiplicity l x = B)
    (decode : Labels l → I) :
    (((slots h l).entries.map (decode ∘ observe h l))).Perm
      (((allLabels l).entries.map decode).flatMap (fun x => List.replicate (h^l.length*B) x)) := by
  classical
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_eq_countP,List.count_eq_countP,replicated,List.countP_map,List.countP_map]
  exact WindowShear.uniform h l flat ((fun i => i == x) ∘ decode)

theorem repeat_passive {z : I → A} {γ : A} {l : List I}
    (law : Distributed z γ l) (p : List J) :
    Distributed (fun i : I × J => z i.1) γ (rows l p) := by
  induction law with
  | zero l h =>
    apply Distributed.zero
    intro i hi
    obtain ⟨s,hs,hi'⟩ := List.mem_flatMap.mp hi
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hi'
    exact h _ hs
  | array l ds a lo hi small eq =>
    apply Distributed.array _ (ds ++ [neutral A p.length]) a lo hi
    · rw [unchanged]; exact small
    · rw [outcomes_pad,List.map_flatMap,rows,List.map_flatMap]
      have e := (eq.map (fun x => List.replicate p.length x)).flatten
      simp only [List.map_map,Function.comp_def,List.map_replicate,List.map_const']
      simpa only [List.map_map,Function.comp_def,List.flatMap_def] using e
  | append _ _ ih jh =>
    rw [rows,List.flatMap_append]
    exact .append ih jh
  | perm _ perm ih =>
    exact .perm ih (by rw [rows,rows,List.flatMap_def,List.flatMap_def]; exact (perm.map _).flatten)

theorem labels_law (A : Type v) [Field A] [LE A] [LT A] [LawfulOrderLT A]
    [IsLinearOrder A] [OrderedRing A] (h : Nat)
    (l : List (Root K P)) (flat : ∀ x, multiplicity l x = B)
    (decode : Labels l → Tuple moves)
    (order : ((allLabels l).entries.map decode).Perm (tuples moves).entries) :
    ((slots h l).entries.map (center A moves ∘ decode ∘ observe h l)).Perm
      (outcomes (digits A moves ++ [neutral A (h^l.length*B)])) := by
  have e := (label_copies h l flat decode).map (center A moves)
  have z := order.map (center A moves)
  rw [uniform] at z
  have t := (z.map (fun x => List.replicate (h^l.length*B) x)).flatten
  rw [outcomes_pad]
  apply List.Perm.trans (by simpa only [List.map_map] using e)
  simpa only [List.flatMap_def,List.map_flatten,List.map_map,Function.comp_def,
    List.map_replicate] using t

/-- The law holds equally on slots h (before padding) and slots
(h+1) (during the six shears). -/
theorem labels (hn : 0 < n) (hk : 0 < k) (d l h : Nat)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (f : List (Root K P)) (flat : ∀ x, multiplicity f x = B)
    (decode : Labels f → Tuple (blockMoves d l bands))
    (order : ((allLabels f).entries.map decode).Perm (tuples (blockMoves d l bands)).entries)
    (extra : List I) :
    Distributed (fun x => scale A n (2*k) *
      center A _ (decode (observe h f x.1))) (gap A n d)
      (rows (slots h f).entries extra) := by
  apply repeat_passive (z:=fun x => scale A n (2*k)*center A _ (decode (observe h f x)))
  apply from_grades (digits:=digits A (blockMoves d l bands) ++ [neutral A (h^f.length*B)])
    hn (by omega : 0 < 2*k) (normalize hn (by omega)) (normalize_gap hn d)
  · rw [unchanged]
    exact block_bound d l bands short
  · have z := (labels_law A h f flat decode order).map (fun x => scale A n (2*k)*x)
    simpa only [List.map_map,Function.comp_def] using z

/-- With all root matrices selected by the full tuple of labels, the
two simultaneous tests run on the same padded row enumeration. -/
theorem vary_grades (hn : 0 < n) (hk : 0 < k) (d l h σ : Nat)
    (bands : List Nat) (short : bands.length ≤ k^2)
    (f : List (Root K P)) (flat : ∀ x, multiplicity f x = B) (few : f.length ≤ 2*d)
    (decode : Labels f → Tuple (blockMoves d l bands))
    (order : ((allLabels f).entries.map decode).Perm (tuples (blockMoves d l bands)).entries)
    (bias : Layer.Bias A) (D : Labels f → WindowShear.Matrices f) (p : Nat) (dir : Bool) :
    let sh := WindowShear.varyShear bias h f D p dir
    let live := rows sh.rows (reserves h (d*σ-f.length)).entries
    Distributed (fun x => scale A n (2*k) * center A _ (decode (observe (h+1) f x.1)))
      (gap A n d) live ∧
    Distributed (fun x => scale A n 2 * sh.grade x.1) (gap A n d) live := by
  have eq : (WindowShear.varyShear bias h f D p dir).rows = (slots (h+1) f).entries :=
    WindowShear.shear_rows h f bias p 1 dir
  dsimp only
  constructor
  · rw [eq]
    exact labels hn hk d l _ bands short f flat decode order _
  · apply passive hn (by decide : 0 < 2) _ _ _ (WindowShear.varyShear bias h f D p dir).law
    apply Std.le_trans (variance_range _).2
    rw [List.length_map,← Semiring.natCast_pow,← Semiring.natCast_mul]
    apply OrderedRing.natCast_le_natCast_of_le
    apply Nat.le_trans (Nat.le_of_eq (WindowShear.shear_bits bias h f p (1:K) dir))
    omega

end ThinMatmul.BlockVariance
