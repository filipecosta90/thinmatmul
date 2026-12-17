import PlaceWireSize

/-! Enumerate the actual row lists without re-generating a suffix
for each head digit. List tails and functions are persistent. Each
product traversal includes building the finite range, following list
links, allocating the pairs and checking the loop indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000
namespace ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
open MultiState (Coord schedule)
open BatchRestriction (axes)
open PackedDigit (cross cross_length)
open Cascade.Compile (Poly)
variable {I U V s W : ℕ}

def expandFee (a b : ℕ) :=
  32*(a+1)*(b+1)*(a.log2+b.log2+8)^2

def expandMax (W : ℕ) := 32*(W+1)*(W+1)*(W+W+8)^2

theorem expand_le {a b : ℕ} (h : 0 < a*b) (e : a*b ≤ W) :
    expandFee a b ≤ expandMax W := by
  have ah : a ≤ W := (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left h)).trans e
  have bh : b ≤ W := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right h)).trans e
  have ha := (Nat.log2_le_self _).trans ah
  have hb := (Nat.log2_le_self _).trans bh
  unfold expandFee expandMax
  gcongr

def tuples : (s : ℕ) → (Fin s → ℕ) → Invoice (List (Fin s → ℕ))
  | 0,_ => ⟨[Fin.elim0],4⟩
  | s+1,f =>
    let b := tuples s (fun j => f j.succ)
    let h := f 0
    ⟨(List.range h).flatMap fun x => b.value.map fun v => Fin.cases x v,
     b.bits+expandFee h b.value.length⟩

theorem tuples_eq (f : Fin s → ℕ) : (tuples s f).value = axes s f := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [tuples,ih,axes]

theorem tuples_le {f : Fin s → ℕ} (p : 0 < (axes s f).length) (h : (axes s f).length ≤ W) :
    (tuples s f).bits ≤ 4+s*expandMax W := by
  induction s with
  | zero => simp [tuples]
  | succ s ih =>
    have e : (axes (s+1) f).length = f 0 * (axes s (fun i => f i.succ)).length := by
      simp [BatchRestriction.axes_length,List.ofFn_succ]
    rw [e] at p h
    have q := Nat.pos_of_mul_pos_left p
    have b := (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right p)).trans h
    rw [Nat.succ_mul,← Nat.add_assoc]
    simp only [tuples,tuples_eq]
    exact Nat.add_le_add (ih q b) (expand_le p h)

def wrap {A : Type} (r : ℕ) (a : Invoice (List A)) :
    Invoice (List (Fin r × A)) :=
  ⟨cross (List.finRange r) a.value,a.bits+expandFee r a.value.length⟩

theorem wrap_le {A : Type} {r : ℕ} {a : Invoice (List A)}
    (p : 0 < (wrap r a).value.length) (h : (wrap r a).value.length ≤ W) :
    0 < a.value.length ∧ a.value.length ≤ W ∧ (wrap r a).bits ≤ a.bits+expandMax W := by
  simp only [wrap,cross_length,List.length_finRange] at p h
  exact ⟨Nat.pos_of_mul_pos_left p,(Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right p)).trans h,
    Nat.add_le_add_left (expand_le p h) _⟩

def prepare (I U V : ℕ) (f : Fin s → ℕ) : Invoice (List (Coord I U V s)) :=
  wrap I (wrap U (wrap V (tuples s f)))

theorem prepare_eq (f : Fin s → ℕ) : (prepare I U V f).value = schedule I U V f := by
  simp only [prepare,wrap,tuples_eq,schedule]

def prepareFee (s W : ℕ) := 4+(s+3)*expandMax W

theorem prepare_le {f : Fin s → ℕ} (p : 0 < (schedule I U V f).length)
    (h : (schedule I U V f).length ≤ W) :
    (prepare I U V f).bits ≤ prepareFee s W := by
  rw [← prepare_eq] at p h
  unfold prepare at p h ⊢
  obtain ⟨p1,h1,a⟩ := wrap_le p h
  obtain ⟨p2,h2,b⟩ := wrap_le p1 h1
  obtain ⟨p3,h3,c⟩ := wrap_le p2 h2
  rw [tuples_eq] at p3 h3
  have d := tuples_le p3 h3
  unfold prepareFee
  rw [Nat.add_mul,show 3*expandMax W = expandMax W+expandMax W+expandMax W by omega]
  omega

theorem prepare_poly {s W : ℕ → ℕ} (a : Poly s) (x : Poly W) :
    Poly (fun i => prepareFee (s i) (W i)) := by
  have c := Poly.constant
  have y := x.add (c 1)
  have z := (((c 32).mul y).mul y).mul (((x.add x).add (c 8)).power 2)
  exact (c 4).add ((a.add (c 3)).mul z)

end ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost
