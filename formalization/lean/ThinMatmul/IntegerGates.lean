import ThinMatmul.GroupedRectLink
import ThinMatmul.GroupedRectCombineMaps

/-! Compile integer scalar operations to additions and subtractions.
One extra register suffices even when a gate reads and writes the
same source. The cost bound charges each scalar by its own bit length.
Clearing a register is free in the Transpose.Network cost model. -/
namespace ThinMatmul.IntegerGates
open Lean.Grind Transpose GroupedRect
variable {R I O : Type}

def Plain (gs : List (Gate Int R)) := ∀ c i, Gate.scale c i ∉ gs

def bill (gs : List (Gate Int R)) := (gs.map Gate.cost).sum

abbrev Temp (R : Type) := R ⊕ Unit
abbrev tmp : Temp R := Sum.inr ()

def digits (i : R) : Nat → Nat → List (Gate Int (Temp R))
  | 0, n => [.clear tmp] ++ if n = 0 then [] else [.add tmp (.inl i)]
  | t+1, n => digits i t (n/2) ++
      (if n%2 = 0 then [.add tmp tmp] else [.add tmp tmp,.add tmp (.inl i)])

theorem digits_plain (i : R) (t n : Nat) : Plain (digits i t n) := by
  intro c j
  induction t generalizing n with
  | zero => rw [digits]; split <;> simp
  | succ t ih =>
    rw [digits]; split <;> simp [ih]

theorem digits_cost (i : R) (t n : Nat) : bill (digits i t n) ≤ 2*t+1 := by
  induction t generalizing n with
  | zero => rw [digits]; split <;> simp [bill,Gate.cost]
  | succ t ih =>
    have h := ih (n/2)
    unfold bill at h
    rw [digits]; split <;> simp [bill,Gate.cost] <;> omega

variable [DecidableEq R]

theorem digits_eval (i : R) (t n : Nat) (h : n < 2^(t+1)) (X : Temp R → Int) :
    let Y := (digits i t n).foldl Gate.run X
    (∀ j : R, Y (.inl j) = X (.inl j)) ∧ Y tmp = (n : Int) * X (.inl i) := by
  induction t generalizing n with
  | zero =>
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp [digits,Gate.run,put,tmp]
  | succ t ih =>
    have small : n/2 < 2^(t+1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2),← Nat.pow_succ]; exact h
    obtain ⟨keep,val⟩ := ih _ small
    rw [digits,List.foldl_append]
    by_cases even : n % 2 = 0
    · have hn : (n : Int) = (n/2 : Nat) + (↑(n/2 : Nat) : Int) := by omega
      simp only [ite_eq_left even,List.foldl_cons,List.foldl_nil,Gate.run,put,
        reduceCtorEq,↓reduceIte,keep,val]
      rw [hn,Int.add_mul]; exact ⟨fun _ => trivial,rfl⟩
    · have hn : (n : Int) = (n/2 : Nat) + (↑(n/2 : Nat) : Int) + 1 := by omega
      simp only [ite_eq_right even,List.foldl_cons,List.foldl_nil,Gate.run,put,
        reduceCtorEq,↓reduceIte,keep,val]
      rw [hn,Int.add_mul,Int.add_mul,Int.one_mul]; exact ⟨fun _ => trivial,rfl⟩

end ThinMatmul.IntegerGates

namespace ThinMatmul.IntegerGates
open Lean.Grind Transpose GroupedRect
variable {R I O : Type}

def expand : Gate Int R → List (Gate Int (Temp R))
  | .scale c i => digits i c.natAbs.log2 c.natAbs ++ [.clear (.inl i),
      if 0 ≤ c then .add (.inl i) tmp else .sub (.inl i) tmp]
  | .clear i => [.clear (.inl i)]
  | .add i j => [.add (.inl i) (.inl j)]
  | .sub i j => [.sub (.inl i) (.inl j)]

def price : Gate Int R → Nat
  | .scale c _ => 2*c.natAbs.log2 + 2
  | g => g.cost

theorem expand_plain (g : Gate Int R) : Plain (expand g) := by
  intro c i
  cases g with
  | scale a j => rw [expand]; split <;> simp [digits_plain j _ _ c i]
  | _ => simp [expand]

theorem expand_bill (g : Gate Int R) : bill (expand g) ≤ price g := by
  cases g with
  | scale a j =>
    have h := digits_cost j a.natAbs.log2 a.natAbs
    unfold bill at h
    rw [expand]; split <;> simp [price,bill,Gate.cost] <;> omega
  | _ => simp [bill,expand,price,Gate.cost]

theorem bitlength (n : Nat) : n < 2^(n.log2+1) := by
  by_cases h : n = 0
  · subst n; exact Nat.pow_pos (by decide)
  · exact (Nat.log2_eq_iff h).mp rfl |>.2

theorem bitlength_le {n B : Nat} (h : n ≤ 2^B) : n.log2 ≤ B := by
  by_cases hn : n = 0
  · subst n; exact Nat.zero_le _
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt hn,Nat.pow_succ]
  have : 0 < 2^B := Nat.pow_pos (by decide)
  omega

theorem scaled [DecidableEq R] (X : Temp R → Int) (c : Int) (i : R) (j : R) :
    ((expand (.scale c i)).foldl Gate.run X) (.inl j) =
      (Gate.scale c i).run (X ∘ Sum.inl) j := by
  obtain ⟨keep,val⟩ := digits_eval i _ _ (bitlength c.natAbs) X
  rw [expand,List.foldl_append]
  by_cases same : j = i
  · subst j
    by_cases h : 0 ≤ c
    · simp [h,Gate.run,put,val,Int.natAbs_of_nonneg h,tmp]
    · have ne : (c.natAbs : Int) = -c := by omega
      simp [h,Gate.run,put,val,ne,Int.neg_mul,tmp]
  · split <;> simp [Gate.run,put,same,keep]

theorem expand_run [DecidableEq R] (X : Temp R → Int) (g : Gate Int R) :
    ((expand g).foldl Gate.run X) ∘ Sum.inl = g.run (X ∘ Sum.inl) := by
  funext j
  cases g with
  | scale c i => exact scaled X c i j
  | _ => simp [expand,Gate.run,put]

end ThinMatmul.IntegerGates

namespace ThinMatmul.IntegerGates
open Lean.Grind Transpose GroupedRect
variable {R I O : Type}

def Bounded (gs : List (Gate Int R)) (B : Nat) :=
  ∀ c i, Gate.scale c i ∈ gs → c.natAbs ≤ 2^B

theorem flat_plain (gs : List (Gate Int R)) : Plain (gs.flatMap expand) := by
  intro c i h
  obtain ⟨g,_,bad⟩ := List.mem_flatMap.mp h
  exact expand_plain g c i bad

theorem flat_cost (gs : List (Gate Int R)) :
    bill (gs.flatMap expand) ≤ (gs.map price).sum := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    simp only [List.flatMap_cons,bill,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (expand_bill g) ih

theorem price_bound {B : Nat} (gs : List (Gate Int R)) (h : Bounded gs B) :
    (gs.map price).sum ≤ (2*B+2) * bill gs := by
  induction gs with
  | nil => simp [bill]
  | cons g gs ih =>
    have first : price g ≤ (2*B+2) * g.cost := by
      cases g with
      | scale c i =>
        have l := bitlength_le (h c i (List.mem_cons_self ..))
        simp [price,Gate.cost]
        omega
      | _ => simp [price,Gate.cost]
    simp only [bill,List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add first (ih (fun c i hi => h c i (List.mem_cons_of_mem _ hi)))

theorem flat_run [DecidableEq R] (gs : List (Gate Int R)) (X : Temp R → Int) :
    ((gs.flatMap expand).foldl Gate.run X) ∘ Sum.inl =
      gs.foldl Gate.run (X ∘ Sum.inl) := by
  induction gs generalizing X with
  | nil => rfl
  | cons g gs ih => rw [List.flatMap_cons,List.foldl_append,ih,expand_run,List.foldl_cons]

variable (C : Network Int I O)

def lower : Network Int I O where
  Reg := Temp C.Reg
  eqReg := by letI := C.eqReg; exact inferInstance
  regs := C.regs.either Dense.one
  distinct := Dense.distinct_sum _ _ C.distinct (by simp [Dense.one])
  inputs := C.inputs
  outputs := C.outputs
  inDistinct := C.inDistinct
  outDistinct := C.outDistinct
  input := Sum.inl ∘ C.input
  output := Sum.inl ∘ C.output
  gates := C.gates.flatMap expand

theorem eval : (lower C).eval = C.eval := by
  letI := C.eqReg
  let a : C.Reg → Temp C.Reg := Sum.inl
  funext X o
  let z := scatter (a ∘ C.input) X C.inputs.entries
  have keep : z ∘ a = scatter C.input X C.inputs.entries := by
    funext i
    rw [Function.comp_apply,show z = scatter (a ∘ C.input) X C.inputs.entries from rfl,
      scatter_at (C.regs.either Dense.one) (lower C).distinct,scatter_at _ C.distinct]
    simp [MultiTensor.delta,a]
  have run := flat_run C.gates z
  rw [show z ∘ Sum.inl = _ from keep] at run
  exact congrFun run (C.output o)

/-- A separate bit-length bound for every scalar in the input program. -/
theorem individual : Plain (lower C).gates ∧ (lower C).eval = C.eval ∧
    (lower C).cost ≤ C.inputs.size + (C.gates.map price).sum :=
  ⟨flat_plain C.gates,eval C,Nat.add_le_add_left (flat_cost C.gates) _⟩

/-- A uniform bound for the same compiled program. No scalar gates remain. -/
theorem compile (B : Nat) (h : ∀ c i, Gate.scale c i ∈ C.gates → c.natAbs ≤ 2^B) :
    Plain (lower C).gates ∧ (lower C).eval = C.eval ∧
      (lower C).cost ≤ (2*B+2)*C.cost := by
  obtain ⟨clean,ok,cost⟩ := individual C
  refine ⟨clean,ok,Nat.le_trans cost ?_⟩
  change _ ≤ (2*B+2) * (C.inputs.size + bill C.gates)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (price_bound _ h)

end ThinMatmul.IntegerGates

namespace ThinMatmul.IntegerGates
open GroupedRect GroupedRect.Combine IntegralList GroupedCopies Transpose
variable {d x y z r e u v : Nat} {F : ListForm Int (Target d x y z) r e}
  (C : Batch F u v)

/-- Keep the bit budgets independent. In a merged list the Bézout
coefficients occur only on the decoder. -/
def Heights (L R D : Nat) := Bounded C.first.gates L ∧ Bounded C.right.gates R ∧
    Bounded C.decode.gates D

def lowerBatch : Batch F u v where
  first := lower C.first
  right := lower C.right
  decode := lower C.decode
  first_ok X p q := by rw [eval]; exact C.first_ok X p q
  right_ok X w := by rw [eval]; exact C.right_ok X w
  decode_ok X o := by rw [eval]; exact C.decode_ok X o

theorem compileBatch {L R D : Nat} (h : Heights C L R D) :
    let V := lowerBatch C
    Plain V.first.gates ∧ Plain V.right.gates ∧ Plain V.decode.gates ∧
      V.first.cost ≤ (2*L+2)*C.first.cost ∧ V.right.cost ≤ (2*R+2)*C.right.cost ∧
      V.decode.cost ≤ (2*D+2)*C.decode.cost := by
  obtain ⟨l,_,lc⟩ := compile C.first L h.1
  obtain ⟨r,_,rc⟩ := compile C.right R h.2.1
  obtain ⟨o,_,oc⟩ := compile C.decode D h.2.2
  exact ⟨l,r,o,lc,rc,oc⟩

end ThinMatmul.IntegerGates
