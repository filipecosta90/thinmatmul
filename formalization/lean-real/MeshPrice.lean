import MeshCatalog

/-! Nine independently guessed logarithmic loan amounts. Each of the
three runs has a row of three bounded natural entries. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ThinMatmul.Aspect.Splits.Mesh
variable {n d : ℕ}

abbrev PriceCode (n d : ℕ) := Fin 3 → Fin 3 → Fin (100*d+2*d*n+1)

def triple {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i=0 then a else if i=1 then b else c

def triples {α : Type} (l : List α) : List (Fin 3 → α) :=
  l.flatMap fun a => l.flatMap fun b => l.map fun c => triple a b c

theorem triple_mem {α : Type} (l : List α) (p : Fin 3 → α) (h : ∀ i, p i ∈ l) :
    p ∈ triples l := by
  apply List.mem_flatMap.mpr
  refine ⟨p 0,h _, List.mem_flatMap.mpr ⟨p 1,h _,List.mem_map.mpr ⟨p 2,h _,?_⟩⟩⟩
  funext i
  fin_cases i <;> rfl

theorem flat_len {α β : Type} {l : List α} {f : α → List β} {k : ℕ}
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length*k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,
                        Nat.succ_mul,add_comm]

theorem triple_len {α : Type} (l : List α) : (triples l).length = l.length^3 := by
  have len (a : α) :
      (l.flatMap fun b => l.map fun c => triple a b c).length = l.length*l.length :=
    flat_len (fun _ => List.length_map _)
  rw [triples,flat_len len]
  ring

def prices (n d : ℕ) : List (PriceCode n d) := triples (triples (List.finRange _))

theorem hit_price (p : PriceCode n d) : p ∈ prices n d :=
  triple_mem _ p fun _ => triple_mem _ _ fun _ => List.mem_finRange _

theorem price_length (n d : ℕ) : (prices n d).length = (100*d+2*d*n+1)^9 := by
  rw [prices,triple_len,triple_len,List.length_finRange,←pow_mul]

theorem amount_bound (hn : n ≤ d) : 100*d+2*d*n+1 ≤ 2^(9*d) := by
  by_cases zero : d=0
  · simp [zero]
  have g : 1≤d := by omega
  have b : d ≤ d^2 := le_self_pow₀ g (by decide)
  have x : d*n ≤ d^2 := by rw [pow_two]; gcongr
  calc
    _ ≤ 2^7*d^2 := by rw [mul_assoc 2];omega
    _ ≤ 2^7*(2^d)^2 := by gcongr; exact Nat.lt_two_pow_self.le
    _ = 2^(7+d*2) := by rw [pow_add,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem price_small (hn : n ≤ d) : (prices n d).length ≤ 2^(81*d) := by
  rw [price_length,show 81*d=9*d*9 by omega,pow_mul]
  exact Nat.pow_le_pow_left (amount_bound hn) _

theorem price_bound (hn : n ≤ d) : (prices n d).length ≤ 2^(1000*d) :=
  (price_small hn).trans (Nat.pow_le_pow_right (by decide) (by omega))

end ThinMatmul.Aspect.Splits.Mesh
