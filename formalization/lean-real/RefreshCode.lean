import RefreshFlag
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5600
namespace ThinMatmul.Border.Refresh
open Real
noncomputable section
variable {m n k a b c i j : ℕ} {p q x y z : ℝ}
variable {s t w : List (Fin 3)} {l r : List ℕ}
variable {Z : Fin 3 → ℝ} {o : Fin 3} {ts us : List ℝ} {w₀ : Path}

def encode : List (Fin 3) → List ℕ → List Flag
  | i::s, a::l => some i :: (List.replicate (a-1) none ++ encode s l)
  | _,_ => []

def lens : List Flag → List ℕ
  | [] => [0]
  | none::t => bump (lens t)
  | some _::t => 0::bump (lens t)

theorem bump_skip (a : ℕ) (u : List Flag) (e : lens u = 0::l) :
    lens (List.replicate a none ++ u) = a::l := by
  induction a with
  | zero => exact e
  | succ a ih => rw [List.replicate_succ,List.cons_append,lens,ih,bump]

theorem strip_skip (a : ℕ) (u : List Flag) :
    (List.replicate a none ++ u).filterMap id = u.filterMap id := by
  induction a with
  | zero => rfl
  | succ a ih => rw [List.replicate_succ,List.cons_append,List.filterMap_cons];exact ih

theorem decode (len : l.length=s.length) (pos : ∀ i ∈ l, 0 < i) :
    (encode s l).filterMap id = s ∧ lens (encode s l) = 0::l ∧ (encode s l).length=l.sum := by
  induction s generalizing l with
  | nil => simp at len;subst l;exact ⟨rfl,rfl,rfl⟩
  | cons i s ih =>
    cases l with
    | nil => simp at len
    | cons a l =>
      have b := pos a (by simp)
      obtain ⟨e,f,g⟩ := ih (Nat.succ.inj len) (fun j h => pos j (by simp [h]))
      rw [encode]
      refine ⟨?_,?_,?_⟩
      · rw [List.filterMap_cons,strip_skip,e];rfl
      · rw [lens,bump_skip _ _ f,bump,Nat.sub_add_cancel b]
      · rw [List.length_cons,List.length_append,List.length_replicate,g,List.sum_cons]
        omega

theorem identify {s t : List (Fin 3)} {l r : List ℕ} (k : ℕ)
    (x : l ∈ boxes k s) (y : r ∈ boxes k t) (e : encode s l=encode t r) :
    s=t ∧ l=r := by
  have a := decode (lengths x) (row_iff.mp (Finset.mem_filter.mp x).1).2.2
  have b := decode (lengths y) (row_iff.mp (Finset.mem_filter.mp y).1).2.2
  rw [e] at a
  exact ⟨a.1.symm.trans b.1,(List.cons.inj (a.2.1.symm.trans b.2.1)).2⟩

end
end ThinMatmul.Border.Refresh
