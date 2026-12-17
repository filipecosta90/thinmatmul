import RamLanes

/-! Construct the tuple structure constants directly from the indexed
input table. Each output entry requires at most one read, a comparison,
a shift and a constant number of arithmetic operations. -/
namespace ThinMatmul.WordRAM
open PackedRam (width width_bounds lanes lane_bits blocks blocks_bounds blocks_min)
open Finset (range)

variable {A B : Type} {s t n m N h u v C : ℕ}
variable [AddCommGroup A]
variable {g : ℕ}
variable {l : List (Digit A)}


theorem generators (l : List (Digit A)) (i : Fin g) (j : ℕ) (hj : j < l.length) :
    generator (layout l g) (i.val*l.length+j) = Pi.single i (generator l j) := by
  have e (is : List (Fin g)) (k : ℕ) (hk : k < is.length) :
      generator (is.flatMap (fun i => l.map (atLane i))) (k*l.length+j) =
        Pi.single is[k] (generator l j) := by
    induction is generalizing k with
    | nil => contradiction
    | cons a is ih =>
      rw [List.flatMap_cons]
      cases k with
      | zero =>
        simp only [generator,zero_mul,zero_add,List.getElem_cons_zero]
        rw [List.getElem?_append_left (by simpa using hj),List.getElem?_map,List.getElem?_eq_getElem hj]
        rfl
      | succ k =>
        simp only [generator,Nat.succ_mul,List.getElem_cons_succ]
        rw [List.getElem?_append_right (by simp;omega),List.length_map,
          show k*l.length+l.length+j-l.length = k*l.length+j by omega]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hi := e (List.finRange g) i.val (by simp)
  rw [List.getElem_finRange] at hi
  exact hi

theorem point_product (φ : A →+ A →+ A) (i j : Fin g) (x y : A) :
    together g φ (Pi.single i x) (Pi.single j y) =
      if i = j then Pi.single i (φ x y) else 0 := by
  funext k
  change φ ((Pi.single i x : Fin g → A) k) ((Pi.single j y : Fin g → A) k) = _
  by_cases hi : k = i
  · subst k
    by_cases same : i = j
    · subst j;simp
    · simp [same]
  · split <;> simp [hi]

def expandCell (d s i j : ℕ) (T : List ℕ) :=
  if i/d = j/d then 2^((i/d)*s)*lookup T (i%d*d+j%d) else 0

def expand (d s g : ℕ) (T : List ℕ) :=
  tabulate ((g*d)*(g*d)) fun i => expandCell d s (i/(g*d)) (i%(g*d)) T

theorem split_lane {d i : ℕ} (h : i < g*d) : i/d < g ∧ i%d < d := by
  have pos : 0 < d := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h)
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr h,Nat.mod_lt _ pos⟩

theorem index_generator (l : List (Digit A)) (i : ℕ) (hi : i < g*l.length) :
    generator (layout l g) i =
      Pi.single (⟨i/l.length,(split_lane hi).1⟩ : Fin g) (generator l (i%l.length)) := by
  have h := generators l (⟨i/l.length,(split_lane hi).1⟩ : Fin g) (i%l.length) (split_lane hi).2
  dsimp only at h
  rw [PackedRam.index_split] at h
  exact h

theorem expanded (D : Instance l) (g : ℕ) :
    Presented (layout l g) (together g D.op) (expand l.length (lengthBits 0 l) g D.input) := by
  intro i hi j hj
  rw [length_layout] at hi hj ⊢
  rw [expand,read_cell (pair_lt hi hj),(unpair hj).1,(unpair hj).2,expandCell,
      D.ok _ (split_lane hi).2 _ (split_lane hj).2,source,source,
      index_generator _ _ hi,index_generator _ _ hj,point_product]
  simp only [Fin.mk.injEq]
  split
  · rw [load_only]
  · rw [load_zero]

def Instance.wide (D : Instance l) (g : ℕ) : Instance (layout l g) :=
  ⟨together g D.op,expand l.length (lengthBits 0 l) g D.input,expanded D g⟩

def repeatMask (s g : ℕ) := strands s (List.replicate g 1)

theorem repeated (l : List (Digit A)) (x : A) (g : ℕ) :
    load 0 (fun _ : Fin g => x) (layout l g) =
      repeatMask (lengthBits 0 l) g * load 0 x l := by
  rw [load_layout,List.ofFn_const]
  unfold repeatMask
  induction g with
  | zero => simp [strands]
  | succ g ih => rw [List.replicate_succ,List.replicate_succ,strands,strands,ih];ring

theorem repeatMask_lt (g s : ℕ) (pos : 0 < s) : repeatMask s g < 2^(g*s) := by
  unfold repeatMask
  induction g with
  | zero => simp [strands]
  | succ g ih =>
    rw [List.replicate_succ,strands,Nat.succ_mul,add_comm (g*s),pow_add]
    exact (Nat.add_lt_add_left (one_lt_pow₀ (by decide : (1:ℕ)<2) pos.ne') _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih)

end ThinMatmul.WordRAM
