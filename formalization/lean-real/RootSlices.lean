import IntegralInitial

/-!
# Applying one bundle of root transforms at a time

The local input contains a reserved index and the active roots. Its
complement is passive during the corresponding program. We only need
the action of each program on a single scaled coordinate vector.
-/
namespace ThinMatmul.RootSlices
open MultiTensor (delta)
noncomputable section
variable {s B C : ℕ} {K : Type} [Lean.Grind.CommRing K]

abbrev Local (C : ℕ) (a : List (Fin s)) := Fin a.length → Fin C
abbrev Outside (C : ℕ) (a : List (Fin s)) := {k : Fin s // k ∉ a} → Fin C

def restrict (a : List (Fin s)) (x : Fin s → Fin C) : Local C a := x ∘ a.get
def outside (a : List (Fin s)) (x : Fin s → Fin C) : Outside C a := fun k => x k.1

def merge (a : List (Fin s)) (v : Local C a) (u : Outside C a) : Fin s → Fin C :=
  fun k => if h : k ∈ a then v ⟨a.idxOf k,List.idxOf_lt_length_of_mem h⟩ else u ⟨k,h⟩

theorem merge_restrict (a : List (Fin s)) (x : Fin s → Fin C) :
    merge a (restrict a x) (outside a x) = x := by
  funext k
  by_cases h : k ∈ a
  · rw [merge,dite_eq_left h,restrict,Function.comp_apply,List.idxOf_get]
  · rw [merge,dite_eq_right h]
    rfl

theorem restrict_merge {a : List (Fin s)} (nd : a.Nodup) (v : Local C a) (u : Outside C a) :
    restrict a (merge a v u) = v := by
  funext k
  rw [restrict,Function.comp_apply,merge,dite_eq_left (List.get_mem a k)]
  exact congrArg v (Fin.ext (List.get_idxOf nd k))

theorem outside_merge (a : List (Fin s)) (v : Local C a) (u : Outside C a) :
    outside a (merge a v u) = u := by
  funext k
  rw [outside,merge,dite_eq_right k.2]

def split {a : List (Fin s)} (nd : a.Nodup) (C : ℕ) :
    (Fin s → Fin C) ≃ Local C a × Outside C a where
  toFun x := (restrict a x,outside a x)
  invFun vu := merge a vu.1 vu.2
  left_inv := merge_restrict a
  right_inv _ := Prod.ext (restrict_merge nd ..) (outside_merge ..)

theorem short {a : List (Fin s)} (nd : a.Nodup) : a.length ≤ s := by
  simpa only [Fintype.card_fin] using
    (show a.length ≤ Fintype.card (Fin s) from nd.length_le_card)

theorem outside_card {a : List (Fin s)} (nd : a.Nodup) (C : ℕ) :
    Fintype.card (Outside C a) = C^(s-a.length) := by
  have e : Fintype.card {k : Fin s // k ∉ a} = s - a.length := by
    rw [Fintype.card_subtype_compl (· ∈ a),Fintype.card_fin]
    congr 1
    have eq : {k : Fin s // k ∈ a} ≃ Fin a.length :=
      ⟨fun k => ⟨a.idxOf k.1,List.idxOf_lt_length_of_mem k.2⟩, fun i => ⟨a.get i,List.get_mem a i⟩,
        fun _ => Subtype.ext (List.idxOf_get _),fun i => Fin.ext (List.get_idxOf nd i)⟩
    exact (Fintype.card_congr eq).trans (Fintype.card_fin _)
  unfold Outside
  rw [Fintype.card_fun,Fintype.card_fin,e]

abbrev Piece (B C : ℕ) (K : Type) (a : List (Fin s)) :=
  (Fin B × Local C a → K) → Fin B × Local C a → K

def point {D : Type} [DecidableEq D] (i : Fin B) (x : D) (z : K) : Fin B × D → K :=
  fun y => if i = y.1 ∧ x = y.2 then z else 0

def Action (W : Fin s → Fin C → Fin C → K) (a : List (Fin s)) (f : Piece B C K a) : Prop :=
  ∀ (i j : Fin B) (x w : Local C a) (z : K), f (point i x z) (j,w) =
    z * (delta i j * (List.ofFn (fun k => W (a.get k) (x k) (w k))).prod)

def lift (a : List (Fin s)) (f : Piece B C K a)
    (v : Fin B × (Fin s → Fin C) → K) : Fin B × (Fin s → Fin C) → K :=
  fun y => f (fun u => v (u.1,merge a u.2 (outside a y.2))) (y.1,restrict a y.2)

def run (f : ∀ a : List (Fin s), Piece B C K a) (l : List (List (Fin s)))
    (v : Fin B × (Fin s → Fin C) → K) :=
  l.foldl (fun u a => lift a (f a) u) v

private def partialValue (W : Fin s → Fin C → Fin C → K) (b : List (Fin s))
    (i : Fin B) (x : Fin s → Fin C) (z : K) (y : Fin B × (Fin s → Fin C)) :=
  if i = y.1 ∧ outside b x = outside b y.2 then
    z * (b.map fun k => W k (x k) (y.2 k)).prod else 0

private theorem outside_iff {b a : List (Fin s)} (nd : (b ++ a).Nodup)
    (x w : Fin s → Fin C) (v : Local C a) :
    outside b x = outside b (merge a v (outside a w)) ↔
      restrict a x = v ∧ outside (b ++ a) x = outside (b ++ a) w := by
  obtain ⟨_,na,dis⟩ := List.nodup_append.mp nd
  constructor
  · intro e
    constructor
    · refine Eq.trans ?_ (restrict_merge na v (outside a w))
      funext k
      exact congrFun e ⟨a.get k,fun h => dis _ h _ (List.get_mem a k) rfl⟩
    · funext k
      have hb : k.1 ∉ b := fun h => k.2 (List.mem_append_left _ h)
      have ha : k.1 ∉ a := fun h => k.2 (List.mem_append_right _ h)
      have eq := congrFun e ⟨k.1,hb⟩
      simp only [outside,merge,dite_eq_right ha] at eq
      exact eq
  · rintro ⟨rfl,e⟩
    funext k
    by_cases h : k.1 ∈ a
    · rw [outside,outside,merge,dite_eq_left h,restrict,Function.comp_apply,List.idxOf_get]
    · have ha : k.1 ∉ b ++ a := fun t => (List.mem_append.mp t).elim k.2 h
      rw [outside,outside,merge,dite_eq_right h]
      exact congrFun e ⟨k.1,ha⟩

private theorem coeff (W : Fin s → Fin C → Fin C → K) {b a : List (Fin s)}
    (nd : (b ++ a).Nodup) (x w : Fin s → Fin C) (v : Local C a) :
    (b.map fun k => W k (x k) (merge a v (outside a w) k)).prod =
      (b.map fun k => W k (x k) (w k)).prod := by
  apply congrArg List.prod
  refine List.map_congr_left fun k h => ?_
  have ha : k ∉ a := fun hit => (List.nodup_append.mp nd).2.2 _ h _ hit rfl
  rw [merge,dite_eq_right ha,outside]

private theorem slice (W : Fin s → Fin C → Fin C → K) {b a : List (Fin s)}
    (nd : (b ++ a).Nodup) (i : Fin B) (x w : Fin s → Fin C) (z : K) :
    (fun u : Fin B × Local C a =>
      partialValue W b i x z (u.1, merge a u.2 (outside a w))) =
    point i (restrict a x)
      (if outside (b ++ a) x = outside (b ++ a) w then
        z * (b.map fun k => W k (x k) (w k)).prod else 0) := by
  funext u
  simp only [partialValue,point,outside_iff nd,coeff _ nd]
  by_cases hi : i = u.1 <;> by_cases hx : restrict a x = u.2 <;>
    by_cases he : outside (b ++ a) x = outside (b ++ a) w <;> simp [hi,hx,he]

private theorem prod_append (u v : List K) :
    (u ++ v).prod = u.prod * v.prod := by
  induction u with
  | nil => exact (Lean.Grind.Semiring.one_mul _).symm
  | cons z u ih =>
    rw [List.cons_append,List.prod_cons,List.prod_cons,ih,Lean.Grind.Semiring.mul_assoc]

private theorem step (W : Fin s → Fin C → Fin C → K) {b a : List (Fin s)}
    (nd : (b ++ a).Nodup) (f : Piece B C K a) (ok : Action W a f)
    (i : Fin B) (x : Fin s → Fin C) (z : K) :
    lift a f (partialValue W b i x z) = partialValue W (b ++ a) i x z := by
  funext y
  obtain ⟨j,w⟩ := y
  rw [lift,slice W nd,ok,partialValue,List.map_append,prod_append]
  let g := fun k => W k (x k) (w k)
  have eq : List.ofFn (fun k => W (a.get k) (restrict a x k) (restrict a w k)) =
      a.map g := by
    change List.ofFn (g ∘ a.get) = _
    rw [← List.map_ofFn,show List.ofFn a.get = a from List.ofFn_getElem]
  rw [eq]
  by_cases h : i = j <;> by_cases e : outside (b ++ a) x = outside (b ++ a) w <;>
    simp [delta,h,e,g,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero,
      Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.mul_assoc]

omit [Lean.Grind.CommRing K] in
theorem lift_passive {a : List (Fin s)} (nd : a.Nodup) (f : Piece B C K a)
    (v : Fin B × (Fin s → Fin C) → K) (u : Outside C a) (j : Fin B) (w : Local C a) :
    lift a f v (j,merge a w u) = f (fun x => v (x.1,merge a x.2 u)) (j,w) := by
  rw [lift,outside_merge,restrict_merge nd]

private theorem partial_run (W : Fin s → Fin C → Fin C → K)
    (f : ∀ a : List (Fin s), Piece B C K a) (l : List (List (Fin s)))
    (ok : ∀ a ∈ l, Action W a (f a)) (b : List (Fin s)) (nd : (b ++ l.flatten).Nodup)
    (i : Fin B) (x : Fin s → Fin C) (z : K) :
    run f l (partialValue W b i x z) = partialValue W (b ++ l.flatten) i x z := by
  induction l generalizing b with
  | nil => simp [run]
  | cons a l ih =>
    rw [List.flatten_cons,← List.append_assoc] at nd ⊢
    change run f l (lift a (f a) (partialValue W b i x z)) = _
    rw [step W (List.nodup_append.mp nd).1 (f a) (ok _ List.mem_cons_self)]
    exact ih (fun c hc => ok _ (List.mem_cons_of_mem _ hc)) _ nd

/-- Successive bundle programs compute the full tensor product, while
preserving the reserved index. No extension from the basis to general
vectors is assumed for this statement. -/
theorem tensor (W : Fin s → Fin C → Fin C → K)
    (f : ∀ a : List (Fin s), Piece B C K a) (l : List (List (Fin s)))
    (flat : l.flatten = List.finRange s) (ok : ∀ a ∈ l, Action W a (f a))
    (i j : Fin B) (x w : Fin s → Fin C) (z : K) :
    run f l (point i x z) (j,w) =
      z * (delta i j * ((List.finRange s).map fun k => W k (x k) (w k)).prod) := by
  have start : point i x z = partialValue W [] i x z := by
    funext y
    have iff : outside [] x = outside [] y.2 ↔ x = y.2 :=
      ⟨fun e => funext fun k => congrFun e ⟨k,by simp⟩,fun e => congrArg (outside []) e⟩
    simp [partialValue,point,iff,Lean.Grind.Semiring.mul_one]
  have finish : outside (List.finRange s) x = outside (List.finRange s) w := by
    funext k
    exact (k.2 (List.mem_finRange k.1)).elim
  have nd : ([] ++ l.flatten).Nodup := by rw [List.nil_append,flat]; exact List.nodup_finRange _
  rw [start,partial_run W f l ok _ nd,List.nil_append,flat]
  by_cases e : i = j <;>
    simp [partialValue,delta,e,finish,Lean.Grind.Semiring.one_mul,Lean.Grind.Semiring.zero_mul,
      Lean.Grind.Semiring.mul_zero]

end
end ThinMatmul.RootSlices
