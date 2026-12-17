import ThinMatmul.PackedPool

/-!
# Aggregate counts determine the crop

Each possible split has an incoming size p. A skipped digit is left
unchanged, an ordinary digit grows to p+1 and an exchange returns
one position. Aggregating the two active counts separately for each
p suffices, even if the numbers of skipped digits differ.
-/
namespace ThinMatmul.PackedPool

abbrev Event := Nat × Option Bool
abbrev History := List Event

def width : Event → Nat
  | (p,none) => p
  | (p,some false) => p+1
  | (_,some true) => 1

def input (x : History) := (x.map Prod.fst).prod
def output (x : History) := (x.map width).prod
def Valid (x : History) := ∀ a ∈ x, 0 < a.1

def result (H V : Nat) (x : History) := crop H V (input x) (output x)

theorem positive {x : History} (ok : Valid x) : 0 < input x ∧ 0 < output x := by
  induction x with
  | nil => exact ⟨Nat.one_pos,Nat.one_pos⟩
  | cons a x ih =>
    obtain ⟨p,b⟩ := a
    have hp : 0 < p := ok _ List.mem_cons_self
    have hw : 0 < width (p,b) := by
      cases b with
      | none => exact hp
      | some b => cases b <;> exact Nat.succ_pos _
    have h := ih fun a ha => ok _ (List.mem_cons_of_mem _ ha)
    exact ⟨Nat.mul_pos hp h.1,Nat.mul_pos hw h.2⟩

theorem input_append (x y : History) : input (x++y) = input x * input y := by
  rw [input,List.map_append,List.prod_append_nat]; rfl

theorem output_append (x y : History) : output (x++y) = output x * output y := by
  rw [output,List.map_append,List.prod_append_nat]; rfl

def active (x : History) := x.filter (fun a => a.2.isSome)

def Same (x y : History) := ∀ p b, x.count (p,some b) = y.count (p,some b)

variable {x y : History} (H V : Nat)

theorem active_perm (same : Same x y) : (active x).Perm (active y) := by
  apply List.perm_iff_count.mpr
  rintro ⟨p,_|b⟩
  · have skip (l : History) : (active l).count (p,none) = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro h
      exact Bool.false_ne_true (List.mem_filter.mp h).2
    rw [skip,skip]
  · rw [active,active,List.count_filter (by rfl),List.count_filter (by rfl)]
    exact same p b

private theorem product_perm {a b : List Nat} (h : a.Perm b) : a.prod = b.prod := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.prod_cons,List.prod_cons,ih]
  | swap => rw [List.prod_cons,List.prod_cons,List.prod_cons,List.prod_cons]; ac_rfl
  | trans _ _ ih h => exact ih.trans h

theorem active_equal (same : Same x y) :
    input (active x) = input (active y) ∧ output (active x) = output (active y) :=
  ⟨product_perm ((active_perm same).map _),product_perm ((active_perm same).map _)⟩

def skipped (l : History) := input (l.filter (fun a => a.2.isNone))

theorem cancel_skips (x : History) :
    input x = skipped x * input (active x) ∧ output x = skipped x * output (active x) := by
  induction x with
  | nil => exact ⟨rfl,rfl⟩
  | cons a x ih =>
    obtain ⟨p,b⟩ := a
    cases b with
    | none =>
      change p*input x = p*skipped x * input (active x) ∧
        p*output x = p*skipped x * output (active x)
      rw [ih.1,ih.2,Nat.mul_assoc,Nat.mul_assoc]
      exact ⟨rfl,rfl⟩
    | some b =>
      change p*input x = skipped x * (p*input (active x)) ∧
        width (p,some b)*output x = skipped x * (width (p,some b)*output (active x))
      rw [ih.1,ih.2,Nat.mul_left_comm p,Nat.mul_left_comm (width _)]
      exact ⟨rfl,rfl⟩

theorem active_result (ok : Valid x) : result H V x = result H V (active x) := by
  have hs : 0 < skipped x := (positive (x:=x.filter (fun a => a.2.isNone))
    (fun a ha => ok a (List.mem_filter.mp ha).1)).1
  obtain ⟨f,g⟩ := cancel_skips x
  rw [result,result,crop,crop,f,g,Nat.mul_left_comm V (skipped x),
    Nat.mul_left_comm (H-1) (skipped x),Nat.mul_left_comm H (skipped x),
    Nat.mul_div_mul_left _ _ hs]

theorem independent (hx : Valid x) (hy : Valid y) (same : Same x y) :
    output x * input y = output y * input x ∧ result H V x = result H V y := by
  obtain ⟨f,g⟩ := active_equal same
  constructor
  · rw [(cancel_skips x).1,(cancel_skips x).2,(cancel_skips y).1,(cancel_skips y).2,f,g]
    ac_rfl
  · rw [active_result H V hx,active_result H V hy,result,result,f,g]

/-- The common exit size is feasible on a different history, even
when the incoming product of reserved digits is different. -/
theorem common_crop (hH : 2 ≤ H) (hx : Valid x) (hy : Valid y) (same : Same x y)
    (room : H * input y < V) :
    (H-2)*(V*output y) < H*input y * result H V x ∧
    result H V x ≤ available V (input y) (output y) := by
  rw [(independent H V hx hy same).2]
  exact crop_bounds hH (positive hy).1 (positive hy).2 room

def batch (p : Nat) (w : List (Option Bool)) : History := w.map (Prod.mk p)

theorem batch_input (p : Nat) (w : List (Option Bool)) : input (batch p w) = p^w.length := by
  simp [batch,input,Function.comp_def,List.map_const',List.prod_replicate_nat]

theorem batch_output (p : Nat) (w : List (Option Bool)) :
    output (batch p w) = p^(w.count none) * (p+1)^(w.count (some false)) := by
  induction w with
  | nil => simp [batch,output]
  | cons b w ih =>
    change width (p,b) * output (batch p w) = _
    rw [ih,List.count_cons,List.count_cons]
    cases b with
    | none => simp [width,Nat.pow_succ']; ac_rfl
    | some b => cases b <;> simp [width,Nat.pow_succ']; ac_rfl

theorem count_choice (w : List (Option Bool)) :
    w.length = w.count none + (w.count (some false) + w.count (some true)) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | none => simp; omega
    | some b => cases b <;> simp <;> omega

theorem batch_ratio (p : Nat) (w : List (Option Bool)) :
    output (batch p w) * p^(w.count (some false)+w.count (some true)) =
      input (batch p w) * (p+1)^(w.count (some false)) := by
  rw [batch_output,batch_input,count_choice w,Nat.pow_add p (w.count none)]
  ac_rfl

end ThinMatmul.PackedPool
