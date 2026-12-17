import RamProduction

/-! An efficient candidate generator need only succeed on the desired
root shapes. The fallback makes it a complete designer on all shapes.
The checked version validates every proposed template on the integer
basis. No fallback is evaluated on an accepted proposal. -/
namespace ThinMatmul.WordRAM
open Straight Universal
variable {a b c n m k : ℕ} {I O : Type}

abbrev Propose := (a b c n : ℕ) → Option (Bundle a b c)

def checked (propose : Propose) : Designer := fun a b c n =>
  match propose a b c n with
  | some p => if verify p.template n then some p.emit else generate a b c n
  | none => generate a b c n

theorem accepted {propose : Propose} {p : Bundle a b c}
    (found : propose a b c n = some p) (small : p.template.work ≤ n)
    (ok : p.template.Correct) : checked propose a b c n = some p.emit := by
  rw [checked,found]
  exact ite_eq_left ((verify_iff ..).mpr ⟨small,ok⟩)

theorem checked_complete (propose : Propose) : Complete (checked propose) := by
  intro a b c n P le ok
  rw [checked]
  split
  · next p _ =>
    split
    · next valid =>
      obtain ⟨sm,good⟩ := (verify_iff ..).mp valid
      exact ⟨p.template,congrArg some (emit_eq _),good,sm⟩
    · exact complete le ok
  · exact complete le ok

def Sound (p : Designer) :=
  ∀ a b c n f, p a b c n = some f →
    ∃ Q : MM a b c, f = machine Q ∧ Q.Correct ∧ Q.work ≤ n

/-- Alternative when the first routine has a proof of soundness.
The integer verifier is then unnecessary. -/
def fallback (p : Designer) : Designer := fun a b c n =>
  match p a b c n with
  | none => generate a b c n
  | some f => some f

theorem sound_complete {p : Designer} (sound : Sound p) : Complete (fallback p) := by
  intro a b c n P le ok
  rw [fallback]
  split
  · exact complete le ok
  · next f hit =>
    obtain ⟨Q,rfl,v,cost⟩ := sound a b c n _ hit
    exact ⟨Q,rfl,v,cost⟩

theorem sound_success {p : Designer} {F : Program} (good : p a b c n = some F) :
    fallback p a b c n = some F := by rw [fallback,good]

theorem read_size (x : I → ℤ) (v : List ℤ) (hx : ∀ i, (x i).natAbs ≤ n)
    (hv : ∀ i ∈ v, i.natAbs ≤ n) (w : Wire I) :
    (Straight.read x v w).natAbs ≤ n := by
  rcases w with _ | (i|j)
  · exact Nat.zero_le _
  · exact hx i
  rw [Straight.read]
  cases hit : v[j]? with
  | none => exact Nat.zero_le _
  | some z => exact hv z (List.mem_of_getElem? hit)

theorem step_size (x : I → ℤ) (v : List ℤ) (hx : ∀ i, (x i).natAbs ≤ 2^n)
    (hv : ∀ i ∈ v, i.natAbs ≤ 2^n) (f : Gate I) :
    ∀ i ∈ step x v f, i.natAbs ≤ 2^(n+1) := by
  intro z hz
  rw [step,List.mem_append,List.mem_singleton] at hz
  rw [pow_succ,mul_two]
  rcases hz with old|rfl
  · exact (hv z old).trans (Nat.le_add_right ..)
  have u := Nat.add_le_add (read_size x v hx hv f.2.1) (read_size x v hx hv f.2.2)
  split
  · rw [sub_eq_add_neg]
    exact (Int.natAbs_add_le ..).trans (by rw [Int.natAbs_neg];exact u)
  · exact (Int.natAbs_add_le ..).trans u

theorem prefix_size (x : I → ℤ) (L : List (Gate I)) (v : List ℤ)
    (hx : ∀ i, (x i).natAbs ≤ 2^n) (hv : ∀ i ∈ v, i.natAbs ≤ 2^n) :
    ∀ i ∈ L.foldl (step x) v, i.natAbs ≤ 2^(n+L.length) := by
  induction L generalizing n v with
  | nil => exact hv
  | cons f fs ih =>
    rw [List.foldl_cons,List.length_cons,show n+(fs.length+1) = n+1+fs.length by omega]
    exact ih _ (fun i => (hx i).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ ..)))
      (step_size x v hx hv f)

theorem output_size (P : Straight.Add I O) (x : I → ℤ)
    (hx : ∀ i, (x i).natAbs ≤ 2^n) (o : O) :
    (P.eval x o).natAbs ≤ 2^(n+P.gates.length) :=
  read_size x _ (fun i => (hx i).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)))
      (prefix_size x _ [] hx (by simp)) _

theorem test_size {P : MM a b c} (small : P.work ≤ n) (x : Grid a b)
    (y : Grid b c) (o : Grid a c) : (P.calcZ (unit x) (unit y) o).natAbs ≤ 2^n := by
  have xx : ∀ i, (unit x i).natAbs ≤ 2^0 := by intro i;unfold unit;split <;> simp
  have yy : ∀ i, (unit y i).natAbs ≤ 2^0 := by intro i;unfold unit;split <;> simp
  have mid (i : P.W) :
      (P.x.eval (unit x) i * P.y.eval (unit y) i).natAbs ≤
        2^((0+P.x.gates.length)+(0+P.y.gates.length)) := by
    rw [Int.natAbs_mul,pow_add]
    exact Nat.mul_le_mul (output_size P.x _ xx i) (output_size P.y _ yy i)
  exact (output_size P.z _ mid o).trans (Nat.pow_le_pow_right (by decide)
    (by unfold Bilinear.work at small;omega))

end ThinMatmul.WordRAM
