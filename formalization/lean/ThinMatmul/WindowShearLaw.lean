import ThinMatmul.WindowShearLabels
import ThinMatmul.BlockVarianceSlots

/-!
# Label counts in padded layers

Every test on the fixed digits has the same multiplicative change
in count. This holds even with different local dimensions at different
labels. When the dimensions are constant, the law is the product of
the original label enumerations.
-/
namespace ThinMatmul.WindowShear
open Lean.Grind ThinMatmul.SpareCopies
open ThinMatmul.Layer (Bias)
universe u v
variable {K : Type u} [CommRing K] {A : Type v} [CommRing A] [LE A] {P : Nat}

/-- Schedules before and after adding spare digits. -/
def slots (h : Nat) : (l : List (Root K P)) → Schedule (Cells h l)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | a::l => ((Schedule.fin h).pair a.schedule).pair (slots h l)

def allLabels : (l : List (Root K P)) → Schedule (Labels l)
  | [] => ⟨[()],fun _ => List.mem_cons_self⟩
  | a::l => a.labels.pair (allLabels l)

variable (h : Nat) (l : List (Root K P))

theorem shear_rows (bias : Bias A) (p : Nat) (r : K) (dir : Bool) :
    (shear bias h p r dir l).rows = (slots (h+1) l).entries := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((Schedule.fin (h+1)).pair a.schedule).entries.flatMap fun i =>
      (shear bias h p r dir l).rows.map fun j => (i,j)) = _
    rw [ih]
    rfl

def volume : List (Root K P) → Nat
  | [] => 1
  | a::l => a.schedule.size * volume l

theorem slots_size : (slots h l).size = h^l.length * volume l := by
  induction l with
  | nil => simp [slots,Schedule.size,volume]; rfl
  | cons a l ih =>
    change (((Schedule.fin h).pair a.schedule).pair (slots h l)).size = _
    rw [Schedule.size_pair,Schedule.size_pair,Schedule.size_fin,ih,List.length_cons,
      Nat.pow_succ,volume]
    ac_rfl

theorem space_eq : Layer.space h (factors l) = (h+1)^l.length * volume l := by
  induction l with
  | nil => simp [Layer.space,volume,factors]
  | cons a l ih =>
    change (h+1)*a.schedule.size*Layer.space h (factors l) = _
    rw [ih,List.length_cons,Nat.pow_succ,volume]
    ac_rfl

private theorem total_scale {X : Type} (s : Schedule X) (c : Nat) (f : X → Nat) :
    s.total (fun x => c * f x) = c * s.total f := by
  unfold Schedule.total
  induction s.entries with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]

private theorem total_const {X : Type} (s : Schedule X) (c : Nat) :
    s.total (fun _ => c) = s.size * c := by
  simp [Schedule.total,Schedule.size,List.map_const',List.sum_replicate_nat]

private theorem total_count {X : Type} (s : Schedule X) (f : X → Bool) :
    s.entries.countP f = s.total (fun x => if f x then 1 else 0) := by
  unfold Schedule.total
  induction s.entries with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

theorem root_mass (a : Root K P) (f : a.X → Nat) :
    a.schedule.total (fun z => f z.1) =
      a.labels.total (fun x => (a.rows x).size * f x) := by
  simp only [Root.schedule,Root.parts,Window.Parts.schedule,Window.Parts.slots,
    Schedule.total,List.map_flatMap,List.map_map,Function.comp_def]
  induction a.labels.entries with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.sum_append,ih,List.map_cons,List.sum_cons]
    simp only [List.map_const',List.sum_replicate_nat,Schedule.size]

def multiplicity : (l : List (Root K P)) → Labels l → Nat
  | [], _ => 1
  | a::l, z => (a.rows z.1).size * multiplicity l z.2

theorem slot_mass (f : Labels l → Nat) :
    (slots h l).total (fun z => f (observe h l z)) =
      h^l.length * (allLabels l).total (fun x => multiplicity l x * f x) := by
  induction l with
  | nil => simp [slots,observe,Schedule.total,allLabels,multiplicity]; rfl
  | cons a l ih =>
    change (((Schedule.fin h).pair a.schedule).pair (slots h l)).total
      (fun z => f (z.1.2.1,observe h l z.2)) = _ *
      (a.labels.pair (allLabels l)).total
        (fun x => (a.rows x.1).size * multiplicity l x.2 * f x)
    rw [Schedule.total_pair,Schedule.total_pair]
    dsimp only
    erw [total_const,Schedule.size_fin,
      Schedule.total_pair,List.length_cons,Nat.pow_succ']
    dsimp only
    have aux (y : Sigma a.I) :=
      ih (fun xs => f (y.1,xs))
    simp only [aux]
    erw [total_scale,Nat.mul_assoc]
    congr 1
    erw [root_mass a (fun y => (allLabels l).total (fun x => multiplicity l x * f (y,x)))]
    simp only [Nat.mul_assoc,total_scale]

private theorem indicator (M : Nat) (b : Bool) :
    M * (if b then 1 else 0) = if b then M else 0 := by
  cases b <;> simp

theorem slot_count (keep : Labels l → Bool) :
    (slots h l).entries.countP (keep ∘ observe h l) =
      h^l.length * (allLabels l).total (fun x => if keep x then multiplicity l x else 0) := by
  rw [total_count]
  have eq := slot_mass h l (fun x => if keep x then 1 else 0)
  simpa only [Function.comp_def,indicator] using eq

/-- The input count of every label event and its count throughout
all the shear layers differ by the same padding factor. -/
theorem padding_law (bias : Bias A) (p : Nat) (r : K) (dir : Bool)
    (keep : Labels l → Bool) :
    h^l.length * (shear bias h p r dir l).rows.countP (keep ∘ observe (h+1) l) =
      (h+1)^l.length * (slots h l).entries.countP (keep ∘ observe h l) := by
  rw [shear_rows,slot_count,slot_count,Nat.mul_left_comm]

theorem uniform {M : Nat} (flat : ∀ x, multiplicity l x = M) (keep : Labels l → Bool) :
    (slots h l).entries.countP (keep ∘ observe h l) =
      h^l.length * M * (allLabels l).entries.countP keep := by
  rw [slot_count,total_count,Nat.mul_assoc,← total_scale _ M]
  simp only [flat,indicator]

section Estimate
variable {n d h : Nat}

/-- With at most n⁶ reserved digits of size at least n¹², padding
uses at most a fraction 2/n⁶ of extra space. -/
theorem spare_bound (hn : 2 ≤ n) (hd : d ≤ n^6) (hh : n^12 ≤ h) :
    n^6*(h+1)^d ≤ (n^6+2)*h^d := by
  have hb : 2 ≤ n^6 := Nat.le_trans hn (Nat.le_self_pow (by decide) _)
  have sq : n^6*n^6 ≤ h := by rw [← Nat.pow_add]; exact hh
  exact BlockVariance.ratio _ hb hd sq

theorem padded_size (hn : 2 ≤ n) (hd : l.length ≤ n^6) (hh : n^12 ≤ h) :
    n^6 * (slots (h+1) l).size ≤ (n^6+2) * (slots h l).size := by
  rw [slots_size,slots_size,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (spare_bound hn hd hh)

theorem padded_count (hn : 2 ≤ n) (hd : l.length ≤ n^6) (hh : n^12 ≤ h)
    (keep : Labels l → Bool) :
    n^6 * (slots (h+1) l).entries.countP (keep ∘ observe (h+1) l) ≤
      (n^6+2) * (slots h l).entries.countP (keep ∘ observe h l) := by
  rw [slot_count,slot_count,← Nat.mul_assoc,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (spare_bound hn hd hh)

theorem reserved_digits {σ ell : Nat} (hn : 2 ≤ n) (roots : d ≤ n^5) (hσ : σ ≤ n)
    (hell : n ≤ 2^ell) :
    n^6 * (2^(12*ell)+1)^(d*σ) ≤ (n^6+2) * (2^(12*ell))^(d*σ) := by
  apply spare_bound hn
  · rw [Nat.pow_succ n 5]
    exact Nat.mul_le_mul roots hσ
  · rw [Nat.mul_comm 12,Nat.pow_mul]
    exact Nat.pow_le_pow_left hell _

end Estimate
end ThinMatmul.WindowShear
